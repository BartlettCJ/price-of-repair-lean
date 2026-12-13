import EdgeLogic

namespace Repair
open RepairCircuits

def Close {α : Type} (R : α → α → Prop) (x y : α) : Prop := x = y ∨ R x y

/-- During one operation the address may move twice only from and to
an exceptional tag. No constraint on the borrowed wire is needed. -/
def Envelope {α W : Type} (R : α → α → Prop) (bad : W → Prop)
    (x y : α × W) : Prop :=
  Close R x.1 y.1 ∨
  (bad x.2 ∧ bad y.2 ∧ ∃ z, Close R x.1 z ∧ Close R z y.1)

variable {ι A K : Type} [DecidableEq ι] [DecidableEq A]

theorem closeOf {i : A} {a b : Bits A} (e : ∀ j, j ≠ i → a j = b j) :
    Close CubeEdge a b := by
  by_cases h : a i = b i
  · left; funext j; by_cases hj : j = i
    · exact hj.symm ▸ h
    · exact e j hj
  · exact Or.inr ⟨i,h,e⟩

namespace Layout
variable {L : Layout ι A K} {s u : Bits ι} {p q : Gates ι} {i : A} {l : ι}

def tagLines : (A ⊕ Option K) → Prop
  | .inl _ => False
  | .inr _ => True

noncomputable def testZero (L : Layout ι A K) (x : Bits ι) := bit (L.readW x = vacant)

def turnCell (L : Layout ι A K) (i : A) (p : Gates ι) :=
  Cell p (L.addr i) L.dirty (L.controls tagLines) (testZero L)

def tagCell (L : Layout ι A K) (j : Option K) (p : Gates ι) :=
  ∃ c f, Cell p (L.tag j) L.dirty c f

theorem tagClose {j : Option K} (e : L.tagCell j q) (hit : Trace q s [l] u) :
    Close CubeEdge (L.readA s) (L.readA u) := by
  obtain ⟨c,f,e⟩ := e
  by_cases h : ∃ i, L.addr i = l
  · obtain ⟨a,rfl⟩ := h
    apply closeOf (i := a)
    intro i hi
    exact (e.stable hit (L.aw i j) (L.ad i) (by simp [hi])).symm
  · left; funext i
    exact (e.stable hit (L.aw i j) (L.ad i)
      (by simpa using (show L.addr i ≠ l from fun d => h ⟨i,d⟩))).symm

/- Holding the struck wire fixed across the four calls suffices, even
if we permit the same hit in each call for this particular lemma. -/
omit [DecidableEq A] in
private theorem preserveSuffix (a : L.turnCell i p) (b : L.tagCell none q)
    {j : A} (hj : j ≠ i) (hit : During (p ++ q) (L.addr j) s u) :
    (∀ k, k ≠ none → L.readW u k = L.readW s k) ∧
    (¬rare (L.readW s) → L.readA u i = L.readA s i) := by
  obtain ⟨c,f,b⟩ := b
  obtain ⟨z,hp,hq⟩ := hit.split
  constructor
  · intro k hk
    exact (hq.stable b (by simpa using hk : L.tag k ≠ L.tag none)
      (L.wd k) (L.wa j k)).trans (hp.stable a (L.wa _ _) (L.wd _) (L.wa _ _))
  · intro hn
    have notC : ¬L.controls tagLines (L.addr j) := by simp [addr,tagLines]
    have he := hp.direct a (by simpa using hj : L.addr j ≠ L.addr i) (L.ad _) notC
    have hv : L.readW s ≠ vacant := fun e => hn (Or.inl e)
    have hz : z (L.addr i) = s (L.addr i) := by simpa [testZero,hv] using he
    exact (hq.stable b (L.aw _ _) (L.ad _) (by simp [Ne.symm hj])).trans hz

theorem addressEnvelope (a : L.turnCell i p) (b : L.tagCell none q)
    (hit : Trace ((p ++ q) ++ (p ++ q)) s [l] u) :
    Envelope CubeEdge rare (L.read s) (L.read u) := by
  have other (j : A) (hj : j ≠ i) (jl : L.addr j ≠ l) : L.readA s j = L.readA u j := by
    obtain ⟨c,f,d⟩ := b
    have e := a.frame (L.addr j) (by simp [hj]) (L.ad _)
    have k := d.frame (L.addr j) (L.aw _ _) (L.ad _)
    have eg (x) : run (p ++ q) x (L.addr j) = x (L.addr j) := by
      simp only [run_append,d.exactRun,toggle_ne (L.aw _ _),a.exactRun,
        toggle_ne (show L.addr j ≠ L.addr i by simp [hj])]
    have t := hit.passive ((e.append k).append (e.append k)) (by simp [jl]) s rfl
    rw [run_append,eg,eg] at t
    exact t.symm
  by_cases h : ∃ j, j ≠ i ∧ L.addr j = l
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨z,g,k⟩ := During.split (p := p ++ q) (q := p ++ q) (Or.inr hit)
    obtain ⟨fs,ts⟩ := preserveSuffix a b hj g
    obtain ⟨fz,tz⟩ := preserveSuffix a b hj k
    have rs : rare (L.readW z) ↔ rare (L.readW s) := by
      rw [rare_iff,rare_iff]
      exact ⟨fun h x hx => (fs x hx).symm.trans (h x hx), fun h x hx => (fs x hx).trans (h x hx)⟩
    by_cases hr : rare (L.readW s)
    · right
      have ru : rare (L.readW u) := (rare_iff _).mpr
        (fun x hx => (fz x hx).trans ((rare_iff _).mp (rs.mpr hr) x hx))
      let m : Bits A := fun t => if t = i then L.readA u t else L.readA s t
      refine ⟨hr,ru,m,closeOf (i := i) ?_,closeOf (i := j) ?_⟩
      · intro t ht; simp [m,ht,read]
      · intro t ht
        change m t = L.readA u t
        by_cases e : t = i
        · simp [m,e]
        · simpa [m,e] using other t e (by simp [ht])
    · left; apply closeOf (i := j)
      intro t ht
      by_cases e : t = i
      · subst t
        exact ((tz (mt rs.mp hr)).trans (ts hr)).symm
      · exact other t e (by simp [ht])
  · exact Or.inl (closeOf (i := i) (fun j hj => other j hj (fun e => h ⟨j,hj,e⟩)))

#print axioms addressEnvelope
end Layout
end Repair

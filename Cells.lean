import Compiler
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

namespace Repair
variable {ι : Type} [DecidableEq ι]

/-- A selective physical toggle with its two frame conditions. -/
structure Cell (p : Gates ι) (t d : ι) (c : ι → Prop) (test : Bits ι → Bool) : Prop where
  exactRun : ∀ s, run p s = toggle t (test s) s
  frame : ∀ j, j ≠ t → j ≠ d → Passive p j
  omitCtrl : ∀ j, j ≠ t → j ≠ d → ¬ c j → Unread p j

theorem makeCell [Finite ι] (t d : ι) (c : ι → Prop) (v : Bits ι) (test : Bits ι → Bool)
    (td : t ≠ d) (ct : ¬c t) (cd : ¬c d)
    (spec : ∀ s, test s = true ↔ ∀ i, c i → s i = v i) :
    ∃ p, Cell p t d c test := by
  classical
  letI := Fintype.ofFinite ι
  let l := (Finset.univ.filter c).toList
  have mem : ∀ i, i ∈ l ↔ c i := by simp [l]
  obtain ⟨p,h⟩ := compile t d l v td (mt (mem t).mp ct) (mt (mem d).mp cd)
  refine ⟨p,?_,?_,?_⟩
  · intro s
    have he : satisfies l v s = test s := by
      apply Bool.eq_iff_iff.mpr
      simp only [spec,satisfies,List.all_eq_true,mem,beq_iff_eq]
    rw [h.ideal,he]
  · intro j jt jd g hg he
    rcases (h.disc g hg).1 with e | e | e
    · exact False.elim (jt (he.symm.trans e))
    · exact False.elim (jd (he.symm.trans e))
    · exact e
  · intro j jt jd jc g hg hj
    exact ((h.disc g hg).2 j hj).elim jt (fun f => f.elim jd (fun k => jc ((mem j).mp k)))

variable {t d i : ι} {c : ι → Prop} {f : Bits ι → Bool} {p q : Gates ι} {x y : Bits ι}

theorem Cell.stable (a : Cell p t d c f) {l : List ι} (tr : Trace p x l y)
    {j : ι} (jt : j ≠ t) (jd : j ≠ d) (hl : j ∉ l) : y j = x j := by
  simpa [a.exactRun,jt] using tr.passive (a.frame j jt jd) hl x rfl

theorem Cell.direct (a : Cell p t d c f) (tr : Trace p x [i] y)
    (hi : i ≠ t) (hd : i ≠ d) (hc : ¬c i) :
    y t = Bool.xor (x t) (f x) := by
  have e := tr.unread (· = i) (fun j h => h.symm ▸ a.omitCtrl i hi hd hc)
    (fun j hj => by simpa using hj) x (fun _ _ => rfl) t hi.symm
  simpa [a.exactRun] using e

omit [DecidableEq ι] in
theorem Unread.append (a : Unread p i) (b : Unread q i) : Unread (p ++ q) i := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

omit [DecidableEq ι] in
theorem Passive.append (a : Passive p i) (b : Passive q i) : Passive (p ++ q) i := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem Trace.agree (tr : Trace p x [i] y) (un : Unread p i)
    {j : ι} (hj : j ≠ i) : y j = run p x j :=
  tr.unread (· = i) (fun _ h => h.symm ▸ un)
    (fun _ h => by simpa using h) x (fun _ _ => rfl) _ hj

/-- Any trace through a concatenation with at most one hit in total splits
into two traces, each either clean or affected by this very same hit. -/
def During (p : Gates ι) (i : ι) (x y : Bits ι) : Prop :=
  y = run p x ∨ Trace p x [i] y

theorem During.split (h : During (p ++ q) i x y) :
    ∃ z, During p i x z ∧ During q i z y := by
  rcases h with he | hit
  · exact ⟨_,Or.inl rfl,Or.inl (he.trans (run_append _ _ _))⟩
  rcases hit.one i with ⟨z,u,v⟩ | e
  · exact ⟨_,.inr u,.inl v⟩
  · exact ⟨_,.inl rfl,.inr e⟩

theorem During.stable (h : During p i x y) (a : Cell p t d c f) {j : ι}
    (jt : j ≠ t) (jd : j ≠ d) (ji : j ≠ i) : y j = x j := by
  rcases h with rfl | h
  · simp [a.exactRun,jt]
  · exact a.stable h jt jd (by simp [ji])

theorem During.direct (h : During p i x y) (a : Cell p t d c f)
    (hi : i ≠ t) (hd : i ≠ d) (hc : ¬c i) :
    y t = Bool.xor (x t) (f x) := by
  rcases h with rfl | h
  · simp [a.exactRun]
  · exact a.direct h hi hd hc

end Repair

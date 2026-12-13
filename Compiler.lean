import Gates

namespace Repair
variable {ι : Type} [DecidableEq ι]

def flipGate (t : ι) : Gate ι := ⟨t, [], by simp, by simp, by simp⟩
def doubleGate (t a b : ι) (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) : Gate ι :=
  ⟨t,[a,b],by simp,by simp [hta,htb],by simp [hab]⟩

def pair (t u i : ι) (v : Bool) (htu : t ≠ u) (hti : t ≠ i) (hui : u ≠ i) : Gates ι :=
  let g := doubleGate t u i htu hti hui
  if v then [g] else [flipGate i, g, flipGate i]

theorem pair_run {t u i : ι} {v : Bool} {htu : t ≠ u} {hti : t ≠ i} {hui : u ≠ i} (s : Bits ι) :
    run (pair t u i v htu hti hui) s = toggle t (s u && (s i == v)) s := by
  funext j
  cases v <;> by_cases a : j = i <;> by_cases b : j = t <;>
    simp_all [pair,run,act,doubleGate,flipGate,toggle,Ne.symm hti]

def satisfies (c : List ι) (v s : Bits ι) : Bool := c.all (fun i => s i == v i)

omit [DecidableEq ι] in
theorem satisfies_eq {c : List ι} {v s z : Bits ι}
    (h : ∀ i ∈ c, s i = z i) : satisfies c v s = satisfies c v z := by
  apply Bool.eq_iff_iff.mpr
  simp only [satisfies,List.all_eq_true]
  exact ⟨fun f j hj => by rw [← h j hj]; exact f j hj,
    fun f j hj => by rw [h j hj]; exact f j hj⟩

def Disciplined (p : Gates ι) (t u : ι) (c : List ι) : Prop :=
  ∀ g ∈ p, (g.target = t ∨ g.target = u ∨ g.controls = []) ∧
    (∀ j ∈ g.controls, j = t ∨ j = u ∨ j ∈ c)

structure Implements (p : Gates ι) (t u : ι) (c : List ι) (v : Bits ι) : Prop where
  ideal : ∀ s, run p s = toggle t (satisfies c v s) s
  disc : Disciplined p t u c

private theorem four {t u i : ι} {c : List ι} {v : Bits ι} {p : Gates ι}
    (htu : t ≠ u) (hti : t ≠ i) (hui : u ≠ i) (ht : t ∉ c) (hu : u ∉ c)
    (a : Implements p u t c v) :
    let b := pair t u i (v i) htu hti hui
    Implements (p ++ b ++ p ++ b) t u (i::c) v := by
  let b := pair t u i (v i) htu hti hui
  change Implements (p ++ b ++ p ++ b) t u (i::c) v
  constructor
  · intro s
    let z := toggle u (satisfies c v s) s
    let w := toggle t (z u && (z i == v i)) z
    have hw : satisfies c v w = satisfies c v s := by
      apply satisfies_eq
      intro j hj
      have tj : j ≠ t := by rintro rfl; exact ht hj
      have uj : j ≠ u := by rintro rfl; exact hu hj
      simp [w,z,tj,uj]
    have hc : satisfies (i::c) v s = ((s i == v i) && satisfies c v s) := rfl
    simp only [b,run_append,a.ideal,pair_run,hc]
    change toggle t _ (toggle u (satisfies c v w) w) = _
    rw [hw]
    have e : (toggle u (satisfies c v s) w) u = s u := by
      simp [w,z,Ne.symm htu]
    have f : (toggle u (satisfies c v s) w) i = s i := by
      simp [w,z,Ne.symm hti,Ne.symm hui]
    rw [e,f]
    funext j
    by_cases hj : j = t
    · subst j
      simp only [toggle_at,toggle_ne htu,w,z,toggle_ne (Ne.symm hui)]
      cases s t <;> cases s u <;> cases satisfies c v s <;> cases (s i == v i) <;> rfl
    by_cases ju : j = u
    · subst j; simp only [toggle_ne hj,e]
    simp [w,z,hj,ju]
  · have hp : Disciplined p t u (i::c) := by
      intro g hg
      obtain ⟨h,k⟩ := a.disc g hg
      constructor
      · exact h.elim (fun e => .inr (.inl e)) (fun e => e.elim .inl (fun d => .inr (.inr d)))
      · intro j hj
        rcases k j hj with d | d | d
        · exact .inr (.inl d)
        · exact .inl d
        · exact .inr (.inr (List.mem_cons_of_mem _ d))
    have hb : Disciplined b t u (i::c) := by
      intro g hg
      simp only [b,pair] at hg
      split at hg <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      · subst g; simp [doubleGate]
      · rcases hg with rfl | rfl | rfl <;> simp [doubleGate,flipGate]
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    · exact hp g h
    · exact hb g h
    · exact hp g h
    · exact hb g h

theorem compile (t u : ι) (c : List ι) (v : Bits ι) (htu : t ≠ u)
    (ht : t ∉ c) (hu : u ∉ c) : ∃ p, Implements p t u c v := by
  induction c generalizing t u with
  | nil =>
    refine ⟨[flipGate t],fun _ => rfl, ?_⟩
    intro g hg
    simp at hg
    subst g
    simp [flipGate]
  | cons i c ih =>
    simp only [List.mem_cons,not_or] at ht hu
    obtain ⟨p,a⟩ := ih u t htu.symm hu.2 ht.2
    exact ⟨_,four htu ht.1 hu.1 ht.2 hu.2 a⟩

/-- On positive controls the recursive computation targets only the target
and the borrowed wire. This records the stronger target condition needed
when negative controls are complemented outside the computation. -/
theorem compile_positive (t u : ι) (c : List ι) (htu : t ≠ u)
    (ht : t ∉ c) (hu : u ∉ c) :
    ∃ p, Implements p t u c (fun _ => true) ∧ ∀ g ∈ p, g.target = t ∨ g.target = u := by
  induction c generalizing t u with
  | nil =>
    refine ⟨[flipGate t], ⟨fun _ => rfl, ?_⟩, ?_⟩
    · intro g hg
      simp at hg
      subst g
      simp [flipGate]
    · intro g hg
      simp at hg
      subst g
      exact Or.inl rfl
  | cons i c ih =>
    simp only [List.mem_cons, not_or] at ht hu
    obtain ⟨p, hp, frame⟩ := ih u t htu.symm hu.2 ht.2
    refine ⟨_, four htu ht.1 hu.1 ht.2 hu.2 hp, ?_⟩
    intro g hg
    simp only [List.mem_append, pair, if_true, if_pos rfl, List.mem_singleton] at hg
    rcases hg with ((h | h) | h) | h
    · exact (frame _ h).symm
    · exact Or.inl (h ▸ rfl)
    · exact (frame _ h).symm
    · exact Or.inl (h ▸ rfl)

variable {t u : ι} {p : Gates ι} {c : List ι} {v x y : Bits ι} {l : List ι}

theorem Implements.locality (a : Implements p t u c v) (tr : Trace p x l y)
    {j : ι} (jt : j ≠ t) (ju : j ≠ u) (hj : j ∉ l) : y j = x j := by
  have h : Passive p j := by
    intro g hg ge
    rcases (a.disc g hg).1 with e | e | e
    · exact False.elim (jt (ge.symm.trans e))
    · exact False.elim (ju (ge.symm.trans e))
    · exact e
  simpa [a.ideal,jt] using tr.passive h hj x rfl

theorem Implements.omitted (a : Implements p t u c v) (tr : Trace p x l y)
    (om : ∀ i ∈ l, i ≠ t ∧ i ≠ u ∧ i ∉ c) {j : ι} (hj : j ∉ l) :
    y j = toggle t (satisfies c v x) x j := by
  have hun : ∀ i ∈ l, Unread p i := by
    intro i hi g hg ig
    obtain ⟨h,k,m⟩ := om i hi
    exact ((a.disc g hg).2 i ig).elim h (fun e => e.elim k m)
  rw [← a.ideal]
  exact tr.unread (· ∈ l) hun (fun _ h => h) x (fun _ _ => rfl) j hj

#print axioms compile
#print axioms Implements.locality
#print axioms Implements.omitted
end Repair

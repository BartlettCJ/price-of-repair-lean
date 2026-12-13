import Memory

namespace Repair
variable {D F M : Type} [DecidableEq D] [DecidableEq F]

/-- A retained word reachable at a reset boundary. The list of hits and
its placement among the gates can be chosen anew at every step. -/
inductive Reach (p : ℕ → Gates (D ⊕ F)) (r : ℕ) (x : Bits D) : ℕ → Bits D → Prop where
  | initial : Reach p r x 0 x
  | next {n u l y} : Reach p r x n u → List.length l ≤ r →
      Trace (p n) (start u) l y → Reach p r x (n+1) (retain y)

def Readable (D F M : Type) [DecidableEq D] [DecidableEq F] (r : ℕ)
    (p : ℕ → Gates (D ⊕ F)) : Prop :=
  ∃ (encode : M → Bits D) (decode : ℕ → Bits D → Option M),
    ∀ i n y, Reach p r (encode i) n y → decode n y = some i

/-- Equivalence of the support definition with a decoder correct on
every possible history at every boundary. -/
theorem stores_iff_readable {r : ℕ} {p : ℕ → Gates (D ⊕ F)} :
    Stores D F M r p ↔ Readable D F M r p := by
  classical
  constructor
  · rintro ⟨S,ne,disj,step⟩
    let enc := fun i => Classical.choose (ne 0 i)
    let dec := fun n y => if h : ∃ i, y ∈ S n i then some (Classical.choose h) else none
    refine ⟨enc,dec,?_⟩
    intro i n y hy
    have hmem : y ∈ S n i := by
      induction hy with
      | initial => exact Classical.choose_spec (ne 0 i)
      | next _ h tr ih => exact step _ _ _ ih _ _ h tr
    have ex : ∃ m, y ∈ S n m := ⟨i,hmem⟩
    rw [show dec n y = some (Classical.choose ex) by simp [dec,ex]]
    congr 1
    by_contra h
    exact Set.disjoint_left.mp (disj n h) (Classical.choose_spec ex) hmem
  · rintro ⟨enc,dec,good⟩
    refine ⟨fun n i => {x | Reach p r (enc i) n x},?_,?_,?_⟩
    · intro n i
      induction n with
      | zero => exact ⟨_,Reach.initial⟩
      | succ n ih =>
        obtain ⟨u,h⟩ := ih
        exact ⟨_,Reach.next h (Nat.zero_le _) (clean _ _)⟩
    · intro n i j ne
      exact Set.disjoint_left.mpr fun y a b =>
        ne (Option.some.inj ((good i n y a).symm.trans (good j n y b)))
    · exact fun _ _ _ hx _ _ h tr => Reach.next hx h tr

#print axioms stores_iff_readable
end Repair

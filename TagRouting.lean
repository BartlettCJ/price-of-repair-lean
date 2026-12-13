import Routing
import Mathlib.Data.Finite.Prod

/-! Fibre routing from tag swaps and double address swaps, with connectivity lemmas. -/

namespace RepairCircuits

open Equiv Relation

variable {α W I : Type*}

/-- An edge changes one coordinate of a Boolean word. -/
def CubeEdge (x y : I → Bool) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

/-- Updating the differing coordinates connects every pair of words in the finite cube. -/
theorem cube_connected [Finite I] [DecidableEq I] (x y : I → Bool) :
    ReflTransGen CubeEdge x y := by
  letI : Fintype I := Fintype.ofFinite I
  have hroute (s : Finset I) : ∀ z : I → Bool, (∀ j, j ∉ s → z j = y j) →
      ReflTransGen CubeEdge z y := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have heq : z = y := funext (fun j => hz j (Finset.not_mem_empty j))
      rw [heq]
    | @insert i s _ ih =>
      intro z hz
      let z' := Function.update z i (y i)
      have step : ReflTransGen CubeEdge z z' := by
        by_cases h : z i = y i
        · change ReflTransGen CubeEdge z (Function.update z i (y i))
          rw [← h, Function.update_eq_self]
        · exact .single ⟨i, by simpa only [z', Function.update_self] using h,
            fun j hj => (Function.update_of_ne hj _ _).symm⟩
      apply step.trans (ih z' ?_)
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_self i (y i) z
      · rw [show z' j = z j from Function.update_of_ne hji _ _]
        exact hz j (by simp [Finset.mem_insert, hji, hj])
  exact hroute Finset.univ x (fun j hj => False.elim (hj (Finset.mem_univ j)))

/-- Product edges use one factor's relation while fixing the other factor. -/
def ProductEdge (R : α → α → Prop) (S : W → W → Prop) (p q : α × W) : Prop :=
  (R p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ S p.2 q.2)

/-- The product of two connected domains is connected by either-coordinate steps. -/
theorem product_connected (D : Set α) (E : Set W) (R : α → α → Prop) (S : W → W → Prop)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ R u v) x y)
    (hE : ∀ s ∈ E, ∀ t ∈ E, ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ S u v) s t)
    : ∀ p ∈ D.prod E, ∀ q ∈ D.prod E,
      ReflTransGen (fun u v => u ∈ D.prod E ∧ v ∈ D.prod E ∧ ProductEdge R S u v) p q := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
  let T : (α × W) → (α × W) → Prop :=
    fun u v => u ∈ D.prod E ∧ v ∈ D.prod E ∧ ProductEdge R S u v
  have haddr : ReflTransGen T (x, s) (y, s) :=
    ReflTransGen.lift (fun u => (u, s))
      (fun _ _ h => ⟨⟨h.1, hx.2⟩, ⟨h.2.1, hx.2⟩, Or.inl ⟨h.2.2, rfl⟩⟩)
      (hD x hx.1 y hy.1)
  have htag : ReflTransGen T (y, s) (y, t) :=
    ReflTransGen.lift (Prod.mk y)
      (fun _ _ h => ⟨⟨hy.1, h.1⟩, ⟨hy.1, h.2.1⟩, Or.inr ⟨rfl, h.2.2⟩⟩)
      (hE s hx.2 t hy.2)
  exact haddr.trans htag

/-- Swaps in each tag fibre, together with double address swaps using tags `a` and `b`,
realize every permutation supported on the fibres above the connected domain `D`.
Tag `c` is a third tag that the double swaps leave fixed. -/
theorem can_of_fixes_fibre_compl [Finite α] [Finite W] [DecidableEq α] [DecidableEq W]
    (D : Set α) (R : α → α → Prop) (S : W → W → Prop)
    (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Can : Perm (α × W) → Prop)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ R u v) x y)
    (hW : ∀ s t, ReflTransGen S s t)
    (hone : Can 1) (hmul : ∀ {p q}, Can p → Can q → Can (p * q))
    (htag : ∀ x ∈ D, ∀ s t, S s t → Can (swap (x, s) (x, t)))
    (haddress : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → R x y →
      Can (swap (x, a) (y, a) * swap (x, b) (y, b)))
    (p : Perm (α × W)) (hp : ∀ z, z.1 ∉ D → p z = z) : Can p := by
  let F : Set (α × W) := {z | z.1 ∈ D}
  have tagPath (x : α) (hx : x ∈ D) (s t : W) : Can (swap (x, s) (x, t)) := by
    have hpath : ReflTransGen (fun u v : α × W => u.1 = x ∧ v.1 = x ∧ S u.2 v.2)
        (x, s) (x, t) :=
      ReflTransGen.lift (Prod.mk x) (fun _ _ h => ⟨rfl, rfl, h⟩) (hW s t)
    refine can_swap_of_path hone hmul ?_ hpath
    rintro ⟨u, i⟩ ⟨v, j⟩ ⟨hu, hv, h⟩
    change u = x at hu
    change v = x at hv
    subst u
    subst v
    exact htag x hx i j h
  have anchorSwap (x y : α) (hx : x ∈ D) (hy : y ∈ D) (hxy : R x y) :
      Can (swap (x, a) (y, a)) := by
    by_cases hne : x = y
    · simpa only [hne, swap_self] using hone
    let A := swap (x, a) (y, a)
    let B := swap (x, b) (y, b)
    let P := A * B
    have hP : Can P := haddress x hx y hy hne hxy
    have hJ := tagPath x hx a c
    have hdisj : A.Disjoint B := by
      intro z
      by_cases hz : z.2 = a
      · right
        apply swap_apply_of_ne_of_ne <;>
          intro heq <;> exact hab (hz.symm.trans (congrArg Prod.snd heq))
      · left
        apply swap_apply_of_ne_of_ne <;> intro heq <;> exact hz (congrArg Prod.snd heq)
    have hinv : P⁻¹ = P := by
      simp only [P, A, B, mul_inv_rev, swap_inv]
      exact hdisj.commute.eq.symm
    have hPa : P (x, a) = (y, a) := by
      rw [show P = A * B from rfl, Perm.mul_apply]
      have hb : B (x, a) = (x, a) := swap_apply_of_ne_of_ne
        (fun h => hab (congrArg Prod.snd h)) (fun h => hab (congrArg Prod.snd h))
      rw [hb]
      exact swap_apply_left _ _
    have hPc : P (x, c) = (x, c) := by
      rw [show P = A * B from rfl, Perm.mul_apply]
      have hb : B (x, c) = (x, c) := swap_apply_of_ne_of_ne
        (fun h => hbc (congrArg Prod.snd h).symm) (fun h => hbc (congrArg Prod.snd h).symm)
      rw [hb]
      exact swap_apply_of_ne_of_ne
        (fun h => hac (congrArg Prod.snd h).symm) (fun h => hac (congrArg Prod.snd h).symm)
    -- Conjugation across the double swap links the untouched tag to the other fibre.
    have hbridge : Can (swap (x, c) (y, a)) := by
      rw [swap_comm, ← hPa, ← hPc, swap_apply_apply, hinv]
      exact hmul (hmul hP hJ) hP
    rw [swap_comm, ← swap_mul_swap_mul_swap (x := (x, a)) (y := (x, c)) (z := (y, a))
      (fun h => hac (congrArg Prod.snd h)) (fun h => hne (congrArg Prod.fst h))]
    exact hmul (hmul hbridge hJ) hbridge
  -- Use address edges at tag a, with tag edges everywhere in each fibre.
  let Edge : (α × W) → (α × W) → Prop := fun u v =>
    (u.1 = v.1 ∧ S u.2 v.2) ∨ (u.2 = a ∧ v.2 = a ∧ R u.1 v.1)
  let Within : (α × W) → (α × W) → Prop := fun u v => u ∈ F ∧ v ∈ F ∧ Edge u v
  have walkTag (x : α) (hx : x ∈ D) (s t : W) : ReflTransGen Within (x, s) (x, t) :=
    ReflTransGen.lift (Prod.mk x) (fun _ _ h => ⟨hx, hx, Or.inl ⟨rfl, h⟩⟩) (hW s t)
  refine can_of_fixes_compl F Edge Can ?_ hone hmul ?_ p hp
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    have walkAddress : ReflTransGen Within (x, a) (y, a) :=
      ReflTransGen.lift (fun z => (z, a))
        (fun _ _ h => ⟨h.1, h.2.1, Or.inr ⟨rfl, rfl, h.2.2⟩⟩) (hD x hx y hy)
    exact (walkTag x hx s a).trans (walkAddress.trans (walkTag y hy a t))
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy (⟨rfl, hst⟩ | ⟨rfl, rfl, hxy⟩)
    · exact htag x hx s t hst
    · exact anchorSwap x y hx hy hxy

end RepairCircuits

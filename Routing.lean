import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype

/-! Routing by transpositions supported inside a connected domain. -/

namespace RepairCircuits

open Equiv

variable {α ι : Type*}

/-- Composing allowed edge swaps realizes the swap of the ends of any path. -/
theorem can_swap_of_path [DecidableEq α] {R : α → α → Prop}
    {Can : Perm α → Prop} (hone : Can 1)
    (hmul : ∀ {p q}, Can p → Can q → Can (p * q))
    (hswap : ∀ {x y}, R x y → Can (swap x y))
    {x y : α} (hpath : Relation.ReflTransGen R x y) : Can (swap x y) := by
  induction hpath with
  | refl => simpa only [swap_self] using hone
  | @tail b c _ hbc hab =>
    have hstep : Can (swap b c) := hswap hbc
    by_cases hxb : x = b
    · simpa only [hxb] using hstep
    by_cases hxc : x = c
    · simpa only [hxc, swap_self] using hone
    rw [swap_comm, ← swap_mul_swap_mul_swap hxb hxc]
    exact hmul (hmul hstep hab) hstep

/-- Every permutation fixing the complement of a finite connected domain is realizable. -/
theorem can_of_fixes_compl [Finite α] [DecidableEq α]
    (D : Set α) (R : α → α → Prop) (Can : Perm α → Prop)
    (hconn : ∀ x ∈ D, ∀ y ∈ D,
      Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ R a b) x y)
    (hone : Can 1) (hmul : ∀ {p q}, Can p → Can q → Can (p * q))
    (hswap : ∀ x ∈ D, ∀ y ∈ D, R x y → Can (swap x y))
    (p : Perm α) (hp : ∀ x, x ∉ D → p x = x) : Can p := by
  classical
  have hall (q : Perm D) : Can (Perm.ofSubtype q) := by
    induction q using Perm.swap_induction_on with
    | one => simpa only [map_one] using hone
    | swap_mul q x y _ ih =>
      rw [map_mul, Perm.ofSubtype_swap_eq]
      exact hmul (can_swap_of_path hone hmul
        (fun h => hswap _ h.1 _ h.2.1 h.2.2) (hconn x x.prop y y.prop)) ih
  obtain ⟨q, hq⟩ := (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ D)).surjective ⟨p, hp⟩
  have hext : Perm.ofSubtype q = p := congrArg Subtype.val hq
  exact hext ▸ hall q

/-- Disjoint source sets fit into disjoint target sets in `D` whenever the
corresponding cardinalities permit it. The permutation fixes the complement of `D`. -/
theorem exists_perm_mapsTo [Finite α] (D : Set α) (U V : ι → Set α)
    (hU : ∀ i, U i ⊆ D) (hV : ∀ i, V i ⊆ D)
    (hu : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hv : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i, (U i).ncard ≤ (V i).ncard) :
    ∃ p : Perm α, (∀ x, x ∉ D → p x = x) ∧ ∀ i, Set.MapsTo p (U i) (V i) := by
  classical
  -- Work on the subtype `D` so the extension cannot move any outside point.
  have hex (i : ι) : Nonempty (U i ↪ V i) := by
    letI : Fintype (U i) := Fintype.ofFinite _
    letI : Fintype (V i) := Fintype.ofFinite _
    apply Function.Embedding.nonempty_of_card_le
    simpa only [← Set.Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hcard i
  let e (i : ι) : U i ↪ V i := Classical.choice (hex i)
  let piece (i : ι) (x : U i) : D := ⟨e i x, hV i (e i x).prop⟩
  have piece_injective (i : ι) : Function.Injective (piece i) := by
    intro x y h
    apply (e i).injective
    apply Subtype.ext
    exact congrArg (fun z : D => z.val) h
  let A : Set D := {x | ∃ i, (x : α) ∈ U i}
  let idx (x : A) : ι := Classical.choose x.prop
  have idx_mem (x : A) : x.val.val ∈ U (idx x) := Classical.choose_spec x.prop
  let f (x : A) : D := piece (idx x) ⟨x.val.val, idx_mem x⟩
  have hf_on (x : A) (i : ι) (hx : x.val.val ∈ U i) :
      f x = piece i ⟨x.val.val, hx⟩ := by
    have hi : idx x = i := by
      by_cases h : idx x = i
      · exact h
      · exact False.elim (Set.disjoint_left.mp (hu _ _ h) (idx_mem x) hx)
    subst i
    rfl
  have hf_mem (x : A) : (f x : α) ∈ V (idx x) := (e (idx x) ⟨_, idx_mem x⟩).prop
  have hf_injective : Function.Injective f := by
    intro x y hxy
    have hi : idx x = idx y := by
      by_cases h : idx x = idx y
      · exact h
      · exact False.elim (Set.disjoint_left.mp (hv _ _ h) (hf_mem x) (hxy.symm ▸ hf_mem y))
    have hy : y.val.val ∈ U (idx x) := hi.symm ▸ idx_mem y
    rw [hf_on x _ (idx_mem x), hf_on y _ hy] at hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : U (idx x) => z.val) (piece_injective _ hxy)
  -- Bijection onto the image, then pair its complement with the unused sources.
  let ef := Equiv.ofInjective f hf_injective
  let q : Perm D := ef.extendSubtype
  refine ⟨Perm.ofSubtype q, fun _ hx => q.ofSubtype_apply_of_not_mem hx, ?_⟩
  intro i x hx
  let xd : D := ⟨x, hU i hx⟩
  have ha : xd ∈ A := ⟨i, hx⟩
  change (Perm.ofSubtype q) xd ∈ V i
  rw [Perm.ofSubtype_apply_coe, ef.extendSubtype_apply_of_mem xd ha]
  change (f ⟨xd, ha⟩ : α) ∈ V i
  rw [hf_on _ i hx]
  exact (e i ⟨x, hx⟩).prop

/-- A single realization can perform all the requested set placements. -/
theorem exists_can_perm_mapsTo [Finite α] [DecidableEq α]
    (D : Set α) (R : α → α → Prop) (Can : Perm α → Prop)
    (hconn : ∀ x ∈ D, ∀ y ∈ D,
      Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ R a b) x y)
    (hone : Can 1) (hmul : ∀ {p q}, Can p → Can q → Can (p * q))
    (hswap : ∀ x ∈ D, ∀ y ∈ D, R x y → Can (swap x y))
    (U V : ι → Set α) (hU : ∀ i, U i ⊆ D) (hV : ∀ i, V i ⊆ D)
    (hu : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hv : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i, (U i).ncard ≤ (V i).ncard) :
    ∃ p : Perm α, Can p ∧ (∀ x, x ∉ D → p x = x) ∧ ∀ i, Set.MapsTo p (U i) (V i) := by
  obtain ⟨p, hp, hmaps⟩ := exists_perm_mapsTo D U V hU hV hu hv hcard
  exact ⟨p, can_of_fixes_compl D R Can hconn hone hmul hswap p hp, hp, hmaps⟩

end RepairCircuits

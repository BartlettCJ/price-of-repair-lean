import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace RepairIso

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Two vertices have Hamming distance at most one. -/
def ClosedNear {n : ℕ} (x y : Cube n) : Prop :=
  x = y ∨ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = y j

noncomputable def neighborhood {n : ℕ} (S : Finset (Cube n)) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun y => ∃ x ∈ S, ClosedNear x y

@[simp] theorem mem_neighborhood {n : ℕ} {S : Finset (Cube n)} {y : Cube n} :
    y ∈ neighborhood S ↔ ∃ x ∈ S, ClosedNear x y := by
  classical
  simp [neighborhood]

theorem subset_neighborhood {n : ℕ} (S : Finset (Cube n)) : S ⊆ neighborhood S :=
  fun x hx => mem_neighborhood.mpr ⟨x, hx, Or.inl rfl⟩

private def prepend {n : ℕ} (b : Bool) : Cube n ↪ Cube (n+1) :=
  ⟨@Fin.cons n (fun _ => Bool) b, @Fin.cons_right_injective n (fun _ => Bool) b⟩

/-- The section at bit `b`, with the first coordinate deleted. -/
noncomputable def sectionAt {n : ℕ} (S : Finset (Cube (n+1))) (b : Bool) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => prepend b x ∈ S

@[simp] private theorem mem_sectionAt {n : ℕ} {S : Finset (Cube (n+1))} {b : Bool} {x : Cube n} :
    x ∈ sectionAt S b ↔ prepend b x ∈ S := by
  classical
  simp [sectionAt]

theorem card_sections {n : ℕ} (S : Finset (Cube (n+1))) :
    (sectionAt S false).card + (sectionAt S true).card = S.card := by
  classical
  let A := (sectionAt S false).map (prepend false)
  let B := (sectionAt S true).map (prepend true)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hyA
    obtain ⟨x', _, h⟩ := Finset.mem_map.mp hyB
    have hoff := congrFun h 0
    simp [prepend] at hoff
  have hunion : A ∪ B = S := by
    ext y
    rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
        exact mem_sectionAt.mp hx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
        exact mem_sectionAt.mp hx
    · intro h
      have hrep : prepend (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
      cases hb : y 0 with
      | false =>
        rw [hb] at hrep
        exact Or.inl (Finset.mem_map.mpr ⟨Fin.tail y, mem_sectionAt.mpr (by rwa [hrep]), hrep⟩)
      | true =>
        rw [hb] at hrep
        exact Or.inr (Finset.mem_map.mpr ⟨Fin.tail y, mem_sectionAt.mpr (by rwa [hrep]), hrep⟩)
  calc
    _ = A.card + B.card := by simp [A, B]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hAB).symm
    _ = S.card := congrArg Finset.card hunion

theorem section_in_neighborhood {n : ℕ} (S : Finset (Cube (n+1))) (a b : Bool) :
    sectionAt S a ⊆ sectionAt (neighborhood S) b := by
  intro x hx
  apply mem_sectionAt.mpr
  refine mem_neighborhood.mpr ⟨prepend a x, mem_sectionAt.mp hx, Or.inr ⟨0, ?_⟩⟩
  intro j hj
  refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j hj
  simp [prepend]

theorem neighborhood_in_section {n : ℕ} (S : Finset (Cube (n+1))) (b : Bool) :
    neighborhood (sectionAt S b) ⊆ sectionAt (neighborhood S) b := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_neighborhood.mp hy
  apply mem_sectionAt.mpr
  refine mem_neighborhood.mpr ⟨prepend b x, mem_sectionAt.mp hx, ?_⟩
  rcases hxy with rfl | ⟨i, hi⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i.succ, fun j => ?_⟩
    refine Fin.cases (fun _ => by simp [prepend]) (fun j hj => ?_) j
    simpa [prepend] using hi j (fun h => hj (congrArg Fin.succ h))

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, Fintype.card_pi_const]

theorem card_le_cube {n : ℕ} (S : Finset (Cube n)) : S.card ≤ 2 ^ n := by
  rw [← cube_card]
  exact S.card_le_univ

end RepairIso

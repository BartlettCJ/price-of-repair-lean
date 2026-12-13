import Packing
import EdgeLogic

/-! Level sets and protected boundaries for the multiple-fault construction. -/

namespace RepairMulti

open RepairPacking RepairCircuits Set

abbrev Address (m l : ℕ) := Word m × Word l
abbrev Point (m l b : ℕ) := Address m l × Word b

/-- Toggle a chosen flag on the whole fibre over a regular address. -/
def flagToggle {m l b : ℕ} (a : Address m l) (i : Fin b) : Equiv.Perm (Point m l b) :=
  Function.Involutive.toPerm (fun p => if p.1 = a then (p.1, Repair.toggle i true p.2) else p) (by
    intro p
    by_cases hp : p.1 = a <;> simp [hp]
    exact Prod.ext hp.symm rfl)

theorem flagToggle_apply {m l b : ℕ} (a : Address m l) (i : Fin b) (p : Point m l b) :
    flagToggle a i p = if p.1 = a then (p.1, Repair.toggle i true p.2) else p := rfl

theorem flagToggle_inv {m l b : ℕ} (a : Address m l) (i : Fin b) :
    (flagToggle a i)⁻¹ = flagToggle a i := rfl

def weight {n : ℕ} (x : Word n) : ℕ := dist x zero

def H {m l b : ℕ} (p q : Point m l b) : Prop :=
  dist p.1.1 q.1.1 + dist p.1.2 q.1.2 + dist p.2 q.2 ≤ 2 ∧ dist p.2 q.2 ≤ 1

theorem H_refl {m l b : ℕ} (p : Point m l b) : H p p := by
  simp [H]

theorem H_symm {m l b : ℕ} {p q : Point m l b} (h : H p q) : H q p := by
  simpa only [H, dist_comm q.1.1 p.1.1, dist_comm q.1.2 p.1.2, dist_comm q.2 p.2] using h

theorem weight_le_add_dist {n : ℕ} (x y : Word n) : weight y ≤ weight x + dist x y := by
  simpa only [weight, dist_comm y x, Nat.add_comm (dist x y)] using dist_triangle y x zero

/-- Closed tag ball of radius `4*j-1`, empty at `j=0`. -/
def tagI (l j : ℕ) : Set (Word l) := {z | weight z < 4 * j}

/-- Closed tag ball of radius `4*j+1`. -/
def tagF (l j : ℕ) : Set (Word l) := {z | weight z ≤ 4 * j + 1}

def annulus (l j : ℕ) : Set (Word l) := tagF l j \ tagI l j

@[simp] theorem mem_tagI {l j : ℕ} (z : Word l) : z ∈ tagI l j ↔ weight z < 4 * j := Iff.rfl
@[simp] theorem mem_tagF {l j : ℕ} (z : Word l) : z ∈ tagF l j ↔ weight z ≤ 4 * j + 1 := Iff.rfl

theorem mem_annulus {l j : ℕ} (z : Word l) : z ∈ annulus l j ↔
    4 * j ≤ weight z ∧ weight z ≤ 4 * j + 1 := by
  change (weight z ≤ 4 * j + 1 ∧ ¬ weight z < 4 * j) ↔ _
  omega

theorem tagI_subset_tagF (l j : ℕ) : tagI l j ⊆ tagF l j := fun z h => by
  rw [mem_tagI] at h
  rw [mem_tagF]
  omega

structure Layers (m l b r : ℕ) where
  K : ℕ → Finset (Word m)
  L : ℕ → Finset (Word m)

namespace Layers

variable {m l b r : ℕ} (A : Layers m l b r)

structure Valid : Prop where
  K_L : ∀ j ≤ r, A.K j ⊆ A.L j
  stepK : ∀ j < r, neighbourhood (A.K j) 2 ⊆ A.K (j + 1)
  stepL : ∀ j < r, neighbourhood (A.L j) 2 ⊆ A.L (j + 1)
  connL : ∀ j ≤ r, ∀ x ∈ A.L j, ∀ y ∈ A.L j, PathWithin (A.L j) x y
  base : A.K r = A.L 0
  flagRoom : r < b
  tagRoom : 4 * r + 1 ≤ l

def I (j : ℕ) : Set (Point m l b) := {p | p.1.1 ∈ A.L j ∧ (weight p.2 ≤ j ∨ p.1.2 ∈ tagI l j)}

def F (j : ℕ) : Set (Point m l b) := {p | p.1.1 ∈ A.K j ∧ (weight p.2 ≤ j ∨ p.1.2 ∈ tagF l j)}

/-- The levels at the beginning of stage `j`. -/
def Level (j k : ℕ) : Set (Point m l b) := if k < j then A.F k else A.I k

/-- The levels within stage `j`, when its current set is `U`. -/
def Mixed (j : ℕ) (U : Set (Point m l b)) (k : ℕ) : Set (Point m l b) :=
  if k < j then A.F k else if k = j then U else A.I k

def Prev (j : ℕ) : Set (Point m l b) := if j = 0 then ∅ else A.F (j - 1)

def Next (j : ℕ) : Set (Point m l b) := if j < r then A.I (j + 1) else univ

/-- Vertices within the stage's data region that can move without affecting
the protected neighbourhood below it or violating the neighbourhood above it. -/
def Free (j : ℕ) : Set (Point m l b) :=
  {p | p.1.1 ∈ A.L j ∧ (∀ q ∈ A.Prev j, ¬ H q p) ∧ ∀ q, H p q → q ∈ A.Next j}

@[simp] theorem mem_I (j : ℕ) (p : Point m l b) :
    p ∈ A.I j ↔ p.1.1 ∈ A.L j ∧ (weight p.2 ≤ j ∨ p.1.2 ∈ tagI l j) := Iff.rfl

@[simp] theorem mem_F (j : ℕ) (p : Point m l b) :
    p ∈ A.F j ↔ p.1.1 ∈ A.K j ∧ (weight p.2 ≤ j ∨ p.1.2 ∈ tagF l j) := Iff.rfl

private theorem data_near {p q : Point m l b} (h : H p q) : dist q.1.1 p.1.1 ≤ 2 := by
  rw [dist_comm]
  have := h.1
  omega

private theorem tag_near {p q : Point m l b} (h : H p q) : weight q.1.2 ≤ weight p.1.2 + 2 := by
  have := h.1
  have := weight_le_add_dist p.1.2 q.1.2
  omega

private theorem flag_near {p q : Point m l b} (h : H p q) : weight q.2 ≤ weight p.2 + 1 := by
  have := h.2
  have := weight_le_add_dist p.2 q.2
  omega

private theorem near_slots {j : ℕ} {p q : Point m l b}
    (hs : weight p.2 ≤ j ∨ p.1.2 ∈ tagF l j) (hpq : H p q) :
    weight q.2 ≤ j + 1 ∨ q.1.2 ∈ tagI l (j + 1) := by
  rcases hs with h | h
  · exact Or.inl ((flag_near hpq).trans (Nat.add_le_add_right h _))
  · have hz := tag_near hpq
    rw [mem_tagF] at h
    right
    rw [mem_tagI]
    omega

theorem near_I (hA : A.Valid) {j : ℕ} (hj : j < r) {p q : Point m l b}
    (hp : p ∈ A.I j) (h : H p q) : q ∈ A.I (j + 1) :=
  ⟨hA.stepL j hj (mem_neighbourhood.mpr ⟨p.1.1, hp.1, data_near h⟩),
    near_slots (hp.2.imp_right (fun htag => tagI_subset_tagF l j htag)) h⟩

theorem near_F (hA : A.Valid) {j : ℕ} (hj : j < r) {p q : Point m l b}
    (hp : p ∈ A.F j) (h : H p q) : q ∈ A.F (j + 1) :=
  ⟨hA.stepK j hj (mem_neighbourhood.mpr ⟨p.1.1, hp.1, data_near h⟩),
    (near_slots hp.2 h).imp_right (fun htag => tagI_subset_tagF l (j + 1) htag)⟩

theorem near_F_to_I (hA : A.Valid) {j : ℕ} (hj : j < r) {p q : Point m l b}
    (hp : p ∈ A.F j) (h : H p q) : q ∈ A.I (j + 1) :=
  ⟨hA.K_L (j + 1) hj (hA.stepK j hj (mem_neighbourhood.mpr ⟨p.1.1, hp.1, data_near h⟩)),
    near_slots hp.2 h⟩

private theorem free_upper (hA : A.Valid) {j : ℕ} {p q : Point m l b}
    (hp : p.1.1 ∈ A.L j) (hs : weight p.2 ≤ j ∨ p.1.2 ∈ tagF l j) (h : H p q) :
    q ∈ A.Next j := by
  by_cases hj : j < r
  · rw [Next, if_pos hj]
    exact ⟨hA.stepL j hj (mem_neighbourhood.mpr ⟨p.1.1, hp, data_near h⟩), near_slots hs h⟩
  · simp [Next, hj]

theorem free_exterior (hA : A.Valid) {j : ℕ} (hj : j ≤ r) {p : Point m l b}
    (hp : p.1.1 ∈ A.L j) (he : p.1.1 ∉ A.K j) (hs : weight p.2 ≤ j ∨ p.1.2 ∈ tagF l j) :
    p ∈ A.Free j := by
  refine ⟨hp, ?_, fun q => A.free_upper hA hp hs⟩
  intro q hq hh
  by_cases hz : j = 0
  · simp only [Prev, if_pos hz, mem_empty_iff_false] at hq
  · rw [Prev, if_neg hz] at hq
    have hpred : j - 1 < r := by omega
    have hk := hA.stepK (j - 1) hpred (mem_neighbourhood.mpr ⟨q.1.1, hq.1, data_near hh⟩)
    exact he (by rwa [show j - 1 + 1 = j by omega] at hk)

theorem free_high_annulus (hA : A.Valid) {j : ℕ} {p : Point m l b}
    (hp : p.1.1 ∈ A.L j) (hf : j < weight p.2) (ht : p.1.2 ∈ annulus l j) :
    p ∈ A.Free j := by
  refine ⟨hp, ?_, fun q => A.free_upper hA hp (Or.inr ht.1)⟩
  intro q hq hh
  by_cases hz : j = 0
  · simp only [Prev, if_pos hz, mem_empty_iff_false] at hq
  · rw [Prev, if_neg hz] at hq
    rcases hq.2 with hlow | htag
    · have := flag_near hh
      omega
    · have := tag_near hh
      have hweight := (mem_annulus _).mp ht
      rw [mem_tagF] at htag
      omega

theorem outgoing_shape {j : ℕ} {p : Point m l b} (hp : p ∈ A.I j \ A.F j) :
    p.1.1 ∈ A.L j ∧ p.1.1 ∉ A.K j ∧ (weight p.2 ≤ j ∨ p.1.2 ∈ tagI l j) :=
  ⟨hp.1.1, fun hk => hp.2 ⟨hk, hp.1.2.imp_right (fun htag => tagI_subset_tagF l j htag)⟩, hp.1.2⟩

theorem destination_shape (hA : A.Valid) {j : ℕ} (hj : j ≤ r) {p : Point m l b}
    (hp : p ∈ A.F j \ A.I j) : p.1.1 ∈ A.K j ∧ j < weight p.2 ∧ p.1.2 ∈ annulus l j := by
  have hk := hp.1.1
  have hl := hA.K_L j hj hk
  have hf : ¬ weight p.2 ≤ j := fun hh => hp.2 ⟨hl, Or.inl hh⟩
  exact ⟨hk, Nat.lt_of_not_ge hf, hp.1.2.resolve_left hf, fun hz => hp.2 ⟨hl, Or.inr hz⟩⟩

end Layers
end RepairMulti

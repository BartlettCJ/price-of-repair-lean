import Packing

/-! The radii and margins used by the repair constructions. -/

namespace RepairPacking

open Finset

theorem volume_mono {m a b : ℕ} (h : a ≤ b) : volume m a ≤ volume m b :=
  card_le_card fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans h)

theorem nonempty_of_deficit {m radius budget : ℕ} {S : Finset (Word m)}
    (h : (volume m radius - S.card) * 2 ^ m ≤ budget)
    (hvol : budget < volume m radius * 2 ^ m) : S.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.sub_zero] at h
  exact (not_le_of_gt hvol) h

theorem injective_of_trimmed_nonempty {m M radius margin : ℕ} {centres : Fin M → Word m}
    (h : ∀ i, (trimmed centres i radius margin).Nonempty) : Function.Injective centres := by
  intro i j heq
  by_contra hne
  obtain ⟨x, hx⟩ := h i
  have hmargin := (mem_trimmed.mp hx).2 j (Ne.symm hne)
  rw [← heq] at hmargin
  omega

/-- The protected region before level `j` in the multiple-fault construction. -/
def innerLayer {m M : ℕ} (centres : Fin M → Word m) (i : Fin M) (s r j : ℕ) : Finset (Word m) :=
  trimmed centres i (s - 2 * (r - j)) (4 * r + 4 * (r - j))

/-- The address region for level `j`, obtained by expanding the common level `K_r`. -/
def outerLayer {m M : ℕ} (centres : Fin M → Word m) (i : Fin M) (s r j : ℕ) : Finset (Word m) :=
  neighbourhood (innerLayer centres i s r r) (2 * j)

theorem neighbourhood_innerLayer_subset {m M s r j : ℕ} {centres : Fin M → Word m}
    {i : Fin M} (hs : 2 * r ≤ s) (hj : j < r) :
    neighbourhood (innerLayer centres i s r j) 2 ⊆ innerLayer centres i s r (j + 1) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_neighbourhood.mp hy
  exact mem_trimmed_of_dist_le hx hxy (by omega) (by omega)

theorem neighbourhood_outerLayer_subset {m M s r j : ℕ} {centres : Fin M → Word m}
    {i : Fin M} :
    neighbourhood (outerLayer centres i s r j) 2 ⊆ outerLayer centres i s r (j + 1) := by
  simpa only [outerLayer, Nat.mul_add, Nat.mul_one] using
    (neighbourhood_neighbourhood_subset (S := innerLayer centres i s r r) (t := 2 * j) (u := 2))

@[simp] theorem outerLayer_zero {m M s r : ℕ} {centres : Fin M → Word m} {i : Fin M} :
    outerLayer centres i s r 0 = innerLayer centres i s r r := by
  ext x
  simp only [outerLayer, Nat.mul_zero, mem_neighbourhood, Nat.le_zero, dist_eq_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem innerLayer_subset_outerLayer {m M s r j : ℕ} {centres : Fin M → Word m} {i : Fin M} :
    innerLayer centres i s r j ⊆ outerLayer centres i s r j := by
  intro x hx
  apply subset_neighbourhood
  exact mem_trimmed_of_dist_le (t := 0) hx (by simp) (by omega) (by omega)

theorem disjoint_outerLayer_top {m M s r : ℕ} {centres : Fin M → Word m} {i j : Fin M}
    (hij : i ≠ j) : Disjoint (outerLayer centres i s r r) (outerLayer centres j s r r) := by
  exact disjoint_neighbourhood_trimmed hij (by omega)

theorem card_outerLayer_le {m M s r j : ℕ} {centres : Fin M → Word m} {i : Fin M} :
    (outerLayer centres i s r j).card ≤ volume m (s + 2 * j) := by
  rw [← card_ball (centres i)]
  apply card_le_card
  apply neighbourhood_subset_ball
  simpa only [innerLayer, Nat.sub_self, Nat.mul_zero, Nat.sub_zero, Nat.add_zero] using
    trimmed_subset_ball centres i s (4 * r)

/-- The multiple-fault regions with unequal radii share a common upper bound on the number lost. -/
theorem exists_innerLayer_card_bound (m M s r : ℕ) :
    ∃ centres : Fin M → Word m, ∀ (i : Fin M) (j : ℕ),
      (volume m (s - 2 * (r - j)) - (innerLayer centres i s r j).card) * 2 ^ m ≤
        (M - 1) * (volume m (s + 8 * r) * volume m s) := by
  obtain ⟨centres, hcentres⟩ := exists_trimmed_card_bound m M s (8 * r)
  exact ⟨centres, fun i j => hcentres i _ _ (by omega) (by omega)⟩

/-- An integer volume bound ensuring all the multiple-fault layers are nonempty. -/
theorem exists_nonempty_innerLayers (m M s r : ℕ)
    (h : (M - 1) * (volume m (s + 8 * r) * volume m s) < volume m (s - 2 * r) * 2 ^ m) :
    ∃ centres : Fin M → Word m, Function.Injective centres ∧ ∀ i j,
      (innerLayer centres i s r j).Nonempty ∧
      (volume m (s - 2 * (r - j)) - (innerLayer centres i s r j).card) * 2 ^ m ≤
        (M - 1) * (volume m (s + 8 * r) * volume m s) := by
  obtain ⟨centres, hcentres⟩ := exists_innerLayer_card_bound m M s r
  have hne (i : Fin M) (j : ℕ) : (innerLayer centres i s r j).Nonempty := by
    apply nonempty_of_deficit (hcentres i j)
    exact h.trans_le (Nat.mul_le_mul_right _ (volume_mono (by omega)))
  exact ⟨centres, injective_of_trimmed_nonempty (fun i => hne i r),
    fun i j => ⟨hne i j, hcentres i j⟩⟩

/-- The core and outer region for one flip, before adding the extra data coordinates. -/
def oneFlipCore {m M : ℕ} (centres : Fin M → Word m) (i : Fin M) (s : ℕ) : Finset (Word m) :=
  trimmed centres i (s - 1) 6

def oneFlipRegion {m M : ℕ} (centres : Fin M → Word m) (i : Fin M) (s : ℕ) : Finset (Word m) :=
  trimmed centres i s 4

theorem neighbourhood_oneFlipCore_subset {m M s : ℕ} {centres : Fin M → Word m} {i : Fin M}
    (hs : 0 < s) : neighbourhood (oneFlipCore centres i s) 1 ⊆ oneFlipRegion centres i s := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_neighbourhood.mp hy
  exact mem_trimmed_of_dist_le hx hxy (by omega) (by omega)

theorem oneFlipRegion_dist_gt {m M s : ℕ} {centres : Fin M → Word m} {i j : Fin M} {x y : Word m}
    (hij : i ≠ j) (hx : x ∈ oneFlipRegion centres i s) (hy : y ∈ oneFlipRegion centres j s) :
    4 < dist x y := trimmed_dist_gt hij hx hy (by omega)

theorem exists_oneFlip_card_bounds (m M s : ℕ) :
    ∃ centres : Fin M → Word m, ∀ i,
      (volume m (s - 1) - (oneFlipCore centres i s).card) * 2 ^ m ≤
        (M - 1) * (volume m (s + 6) * volume m s) ∧
      (volume m s - (oneFlipRegion centres i s).card) * 2 ^ m ≤
        (M - 1) * (volume m (s + 6) * volume m s) := by
  obtain ⟨centres, hcentres⟩ := exists_trimmed_card_bound m M s 6
  exact ⟨centres, fun i => ⟨hcentres i (s - 1) 6 (by omega) (by omega),
    hcentres i s 4 (by omega) (by omega)⟩⟩

end RepairPacking

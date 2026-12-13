import IsoCube
import IsoRecurrence

namespace RepairIso

/-- The concave interpolation of the ball growth points is a lower bound for
the closed vertex-neighbourhood in every dimension. -/
theorem neighborhood_profile (n : ℕ) (S : Finset (Cube n)) :
    profile n S.card ≤ ((neighborhood S).card : ℚ) := by
  induction n with
  | zero =>
    have hCard := card_le_cube S
    simp only [pow_zero] at hCard
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
    · simp [h]
    · have hF : profile 0 1 = 1 := by
        simpa only [volume_one, volume_two, zero_add, Nat.cast_one] using
          profile_volume 0 1 (by decide) (by decide)
      rw [h, Nat.cast_one, hF]
      have hSub := Finset.card_le_card (subset_neighborhood S)
      rw [h] at hSub
      exact_mod_cast hSub
  | succ n ih =>
    let A := sectionAt S false
    let B := sectionAt S true
    let C := sectionAt (neighborhood S) false
    let D := sectionAt (neighborhood S) true
    have hs : A.card+B.card = S.card := card_sections S
    have hn : C.card+D.card = (neighborhood S).card := card_sections (neighborhood S)
    have hB : (B.card : ℚ) ≤ C.card := by
      exact_mod_cast Finset.card_le_card (section_in_neighborhood S true false)
    have hA : (A.card : ℚ) ≤ D.card := by
      exact_mod_cast Finset.card_le_card (section_in_neighborhood S false true)
    have hC : ((neighborhood A).card : ℚ) ≤ C.card := by
      exact_mod_cast Finset.card_le_card (neighborhood_in_section S false)
    have hD : ((neighborhood B).card : ℚ) ≤ D.card := by
      exact_mod_cast Finset.card_le_card (neighborhood_in_section S true)
    have h1 := max_le (le_trans (ih A) hC) hB
    have h2 := max_le (le_trans (ih B) hD) hA
    rw [← hs, ← hn, Nat.cast_add, Nat.cast_add]
    exact (profile_split n A.card B.card (card_le_cube A) (card_le_cube B)).trans
      (add_le_add h1 h2)

/-- A nonempty set expanding by a factor at most two exceeds the volume of
every radius-`k` ball with `3*k+2 < n`. -/
theorem volume_lt_card_of_small_neighborhood {n k : ℕ} {S : Finset (Cube n)}
    (hS : S.Nonempty) (hN : (neighborhood S).card ≤ 2*S.card) (hk : 3*k+2 < n) :
    (∑ i ∈ Finset.range (k+1), n.choose i) < S.card := by
  rw [← volume_eq_sum]
  by_contra! h
  have hx : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hu : (S.card : ℚ) ≤ volume n (k+1) := by exact_mod_cast h
  have hN' : ((neighborhood S).card : ℚ) ≤ 2*(S.card : ℚ) := by exact_mod_cast hN
  exact (not_lt_of_ge hN') ((profile_gt_twice n k hk hx hu).trans_le (neighborhood_profile n S))

end RepairIso

#print axioms RepairIso.volume_lt_card_of_small_neighborhood

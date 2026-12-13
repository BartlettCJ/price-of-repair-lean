import Packing
import Mathlib.Data.Finset.Powerset

/-! Hamming-ball volumes, counted by the positions of the ones. -/

namespace RepairPacking

open Finset
open scoped BigOperators

private def support {m : ℕ} (x : Word m) : Finset (Fin m) :=
  univ.filter fun i => x i = true

private def indicator {m : ℕ} (s : Finset (Fin m)) : Word m :=
  fun i => decide (i ∈ s)

private theorem dist_zero_eq_card_support {m : ℕ} (x : Word m) :
    dist x zero = (support x).card := by
  simp [dist, support]

private theorem support_indicator {m : ℕ} (s : Finset (Fin m)) : support (indicator s) = s := by
  ext i
  simp [support, indicator]

private theorem indicator_support {m : ℕ} (x : Word m) : indicator (support x) = x := by
  funext i
  simp [support, indicator]

/-- The layer of words with exactly `k` ones is in bijection with the `k`-element subsets. -/
theorem card_layer (m k : ℕ) :
    (univ.filter fun x : Word m => dist x zero = k).card = m.choose k := by
  calc
    _ = ((univ : Finset (Fin m)).powersetCard k).card := by
      refine card_bij' (fun x _ => support x) (fun s _ => indicator s) ?_ ?_
        (fun x _ => indicator_support x) (fun s _ => support_indicator s)
      · intro x hx
        have hweight := (mem_filter.mp hx).2
        exact mem_powersetCard.mpr ⟨subset_univ _, (dist_zero_eq_card_support x).symm.trans hweight⟩
      · intro s hs
        have hcard := (mem_powersetCard.mp hs).2
        exact mem_filter.mpr ⟨mem_univ _, by rw [dist_zero_eq_card_support, support_indicator, hcard]⟩
    _ = m.choose k := by simp [card_powersetCard]

theorem volume_eq_sum_choose (m radius : ℕ) :
    volume m radius = ∑ k ∈ range (radius + 1), m.choose k := by
  calc
    _ = (univ.filter fun x : Word m => dist x zero ∈ range (radius + 1)).card := by
      simp only [volume, ball, mem_range, Nat.lt_succ_iff]
    _ = ∑ k ∈ range (radius + 1), (univ.filter fun x : Word m => dist x zero = k).card :=
      (sum_card_fiberwise_eq_card_filter univ (range (radius + 1)) (fun x : Word m => dist x zero)).symm
    _ = _ := sum_congr rfl fun k _ => card_layer m k

end RepairPacking

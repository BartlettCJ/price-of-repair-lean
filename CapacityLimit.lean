import CapacityUpper
import Mathlib.Data.Nat.Lattice

namespace Repair

open Filter
open scoped Topology

private theorem CanStore.card_le_cube {n b r M : ℕ} (h : CanStore n b r M) : M ≤ 2^n := by
  classical
  obtain ⟨D, F, fD, _, _, _, hwidth, _, _, S, hne, hdisj, _⟩ := h
  letI := fD
  letI := Fintype.ofFinite D
  have hasWord (m : Fin M) : ∃ w : Bits D, w ∈ S 0 m := hne 0 m
  choose w hw using hasWord
  have hinj : Function.Injective w := by
    intro a b he
    by_contra hneab
    have hb := hw b
    rw [← he] at hb
    exact Set.disjoint_left.mp (hdisj 0 hneab) (hw a) hb
  have hcount := Fintype.card_le_of_injective w hinj
  change Fintype.card (Fin M) ≤ Fintype.card (D → Bool) at hcount
  rw [Fintype.card_fun] at hcount
  have hcount' : M ≤ 2^(Nat.card D) := by simpa [Nat.card_eq_fintype_card] using hcount
  exact hcount'.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem fixedStore_one {n b r : ℕ} (hb : b ≤ n) : FixedStore n b r 1 := by
  refine ⟨Fin (n-b), Fin b, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, [], ?_⟩
  · simp [Nat.card_eq_fintype_card, Nat.sub_add_cancel hb]
  · simp [Nat.card_eq_fintype_card]
  · apply Stores.ofFixed (fun _ => Set.univ)
    · exact fun _ => ⟨fun _ => false, Set.mem_univ _⟩
    · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
    · exact fun _ _ _ _ _ _ _ => Set.mem_univ _

/-- Largest number of messages storable indefinitely. When `b ≤ n`, the
supremum is a maximum and is attained by a time-dependent schedule. -/
noncomputable def maxMessages (n b r : ℕ) : ℕ := sSup {M : ℕ | CanStore n b r M}

private theorem canStore_bdd (n b r : ℕ) : BddAbove {M : ℕ | CanStore n b r M} :=
  ⟨2^n, fun _ h => CanStore.card_le_cube h⟩

theorem CanStore.le_maxMessages {n b r M : ℕ} (h : CanStore n b r M) : M ≤ maxMessages n b r :=
  le_csSup (canStore_bdd n b r) h

theorem canStore_maxMessages {n b r : ℕ} (h : b ≤ n) : CanStore n b r (maxMessages n b r) :=
  Nat.sSup_mem ⟨1, (fixedStore_one h).canStore⟩ (canStore_bdd n b r)

private theorem rate_mono (n : ℕ) : Monotone (rate n) := by
  intro A B hAB
  have hlog : Real.log (A : ℝ) ≤ Real.log (B : ℝ) := by
    by_cases ha : A = 0
    · subst A
      rw [Nat.cast_zero, Real.log_zero]
      by_cases hb : B = 0
      · simp [hb]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hAB)
  exact div_le_div_of_nonneg_right hlog
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

/-- The finite-width converse and an eventual fixed-circuit lower bound
give the capacity limit for the largest feasible message count. -/
theorem tendsto_maxMessages_rate
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ M, FixedStore n 2 1 M ∧ capacity - ε < rate n M) :
    Tendsto (fun n : ℕ => rate n (maxMessages n 2 1)) atTop (𝓝 capacity) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hLower (capacity-a) (sub_pos.mpr ha)] with n hn
    obtain ⟨M, hM, hrate⟩ := hn
    have hEq : capacity - (capacity-a) = a := by ring
    rw [hEq] at hrate
    exact hrate.trans_le (rate_mono n hM.canStore.le_maxMessages)
  · intro b hb
    filter_upwards [eventually_rate_lt_capacity_add (b-capacity) (sub_pos.mpr hb),
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hrate := hn (maxMessages n 2 1) (canStore_maxMessages hn2)
    have hEq : capacity + (b-capacity) = b := by ring
    rwa [hEq] at hrate

end Repair

#print axioms Repair.tendsto_maxMessages_rate

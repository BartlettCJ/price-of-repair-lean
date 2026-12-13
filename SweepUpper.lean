import SweepUpperExpand
import CapacityLimit

namespace Repair

open Filter
open scoped Topology

private theorem sweep_rate_le_of_pack {d k M : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hpack : M * RepairPacking.volume d k ≤ 2^d) :
    rate d M ≤ 1 - (Real.log (RepairPacking.volume d k : ℝ) / d) / Real.log 2 := by
  let V := RepairPacking.volume d k
  have hV : 0 < V := sweep_volume_pos d k
  have hcast : (M : ℝ) * (V : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hpack
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hV' : 0 < (V : ℝ) := by exact_mod_cast hV
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.log_le_log (mul_pos hM' hV') hcast
  rw [Real.log_mul hM'.ne' hV'.ne', Real.log_pow] at hlo
  have hdiv : Real.log (M : ℝ) / d ≤ Real.log 2 - Real.log (V : ℝ)/d := by
    apply (div_le_iff₀ hd').mpr
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne']
    linarith
  calc
    rate d M = (Real.log (M : ℝ) / d) / Real.log 2 := (div_div ..).symm
    _ ≤ (Real.log 2 - Real.log (V : ℝ)/d) / Real.log 2 :=
      div_le_div_of_nonneg_right hdiv hl.le
    _ = _ := by rw [sub_div, div_self hl.ne']

/-- The first-cut converse holds for all large physical widths, uniformly
over the allowed time-dependent schedules. -/
theorem eventually_rate_lt_sweepCapacity_add {b r : ℕ} (hr : 0 < r) (hb : r < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M, CanStore n b r M → rate n M < sweepCapacity b r + ε := by
  let α := sweepAlpha b r
  have hα : 1 < α := (sweepAlpha_spec hr hb).1
  have hnear : ∀ᶠ a in 𝓝 α, sweepRate (sweepRadius a) < sweepCapacity b r + ε :=
    (continuousAt_sweepRate_radius hα).tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hright : ∀ᶠ a in 𝓝[>] α, sweepRate (sweepRadius a) < sweepCapacity b r + ε :=
    hnear.filter_mono nhdsWithin_le_nhds
  obtain ⟨β,hβ,hαβ⟩ := (hright.and self_mem_nhdsWithin).exists
  obtain ⟨a,ha,hdom⟩ := exists_rat_btwn (show α < β from hαβ)
  let p := sweepRadius β
  have hβ1 : 1 < β := hα.trans hαβ
  have ha1 : (1 : ℚ) < a := by exact_mod_cast hα.trans ha
  obtain ⟨hp, hh⟩ := sweepRadius_mem hβ1
  have hratio : (1-p)/p = β := sweepRadius_ratio (zero_le_one.trans hβ1.le)
  have hW := two_pow_lt_W_of_alpha_lt hr hb ha
  have hpack := eventually_sweep_expansion hr ha1 hp hh (hratio.symm ▸ hdom) hW
  let k (d : ℕ) := ⌊p*d⌋₊
  let bound (d : ℕ) := 1 - (Real.log (RepairPacking.volume d (k d) : ℝ) / d) / Real.log 2
  have hvol := RepairPacking.tendsto_log_volume_div hp hh (RepairPacking.tendsto_nat_floor_mul_div hp.le)
  have hlimit : Tendsto bound atTop (𝓝 (sweepRate p)) := by
    simpa only [bound, sweepRate, neg_div, sub_neg_eq_add] using
      tendsto_const_nhds.sub (hvol.div_const (Real.log 2))
  have hB := (hlimit.comp (tendsto_sub_atTop_nat b)).eventually_lt_const hβ
  filter_upwards [(tendsto_sub_atTop_nat b).eventually hpack, hB,
    eventually_gt_atTop b] with n hexpand hbound hn
  intro M hStore
  by_cases hzero : M = 0
  · subst M
    simpa [rate] using add_pos (sweepCapacity_pos hr hb) hε
  have hM : 0 < M := Nat.pos_of_ne_zero hzero
  obtain ⟨D, F, fD, fF, d, f, hwidth, hflags, circ, hs⟩ := hStore
  letI := fD
  letI := fF
  letI := d
  letI := f
  have hd : Nat.card D = n-b := by omega
  have hexpand' : ∀ A : Finset (RepairIso.Cube (Nat.card D)), A.Nonempty →
      A.card ≤ RepairPacking.volume (n-b) (k (n-b)) →
      2^(Nat.card F) * A.card < ∑ i ∈ Finset.range (r+1),
        (Nat.card F).choose i * (RepairPacking.neighbourhood A (r-i)).card := by
    rw [hd,hflags]
    exact hexpand
  have hpack' := hs.card_mul_le_of_first_cut (sweep_volume_pos (n-b) (k (n-b))) hexpand'
  have hcard : Nat.card (Fin M) = M := by simp [Nat.card_eq_fintype_card]
  rw [hcard, hd] at hpack'
  have hrate : rate n M ≤ rate (n-b) M := by
    have hdim : 0 < (↑(n-b) : ℝ) := by exact_mod_cast (show 0 < n-b by omega)
    have hdim' : (↑(n-b) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n b
    have hmsg : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left (Real.log_nonneg hmsg) (mul_pos hdim hl)
      (mul_le_mul_of_nonneg_right hdim' hl.le)
  exact hrate.trans_lt ((sweep_rate_le_of_pack (by omega) hM hpack').trans_lt hbound)

theorem eventually_maxMessages_rate_lt_sweepCapacity_add {b r : ℕ} (hr : 0 < r) (hb : r < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, rate n (maxMessages n b r) < sweepCapacity b r + ε := by
  filter_upwards [eventually_rate_lt_sweepCapacity_add hr hb ε hε,
    eventually_ge_atTop b] with n h hn
  exact h _ (canStore_maxMessages hn)

end Repair

#print axioms Repair.eventually_maxMessages_rate_lt_sweepCapacity_add

import SweepUpper

namespace Repair

open Filter Finset RepairPacking
open scoped Topology

/-- The minimum size of a closed radius-`j` neighbourhood at cardinality `s`. -/
noncomputable def minNeighbourhood (d j s : ℕ) : ℕ :=
  sInf {v | ∃ A : Finset (RepairPacking.Word d), A.card = s ∧ (neighbourhood A j).card = v}

private theorem card_word_finset (d : ℕ) : (univ : Finset (RepairPacking.Word d)).card = 2 ^ d := by
  simp [RepairPacking.Word, Fintype.card_pi_const]

/-- Lemma 2.1. This also applies to a scheme with zero messages. -/
theorem Stores.common_support_bound {D F M : Type} [DecidableEq D] [DecidableEq F]
    [Finite M] {d b r : ℕ} (e : D ≃ Fin d) (f : F ≃ Fin b) (hb : r < b)
    {p : ℕ → Gates (D ⊕ F)} (hStore : Stores D F M r p) :
    ∃ s ≥ 1, Nat.card M * s ≤ 2 ^ d ∧
      (∑ i ∈ range (r+1), b.choose i * minNeighbourhood d (r-i) s) ≤ 2 ^ b * s := by
  classical
  letI := Fintype.ofFinite M
  by_cases hm : Nonempty M
  · obtain ⟨S, hne, hsep, hclose⟩ := hStore
    let T (t : ℕ) (m : M) : Finset (RepairPacking.Word d) :=
      univ.filter fun z => (fun j => z (e j)) ∈ S t m
    have memT (t m z) : z ∈ T t m ↔ (fun j => z (e j)) ∈ S t m := by simp [T]
    have pack (t s : ℕ) (hs : ∀ m, s ≤ (T t m).card) : Nat.card M * s ≤ 2 ^ d := by
      have hd : (univ : Finset M).toSet.PairwiseDisjoint (T t) := by
        intro i _ j _ hij
        exact disjoint_left.mpr fun z hi hj =>
          Set.disjoint_left.mp (hsep t hij) ((memT t i z).mp hi) ((memT t j z).mp hj)
      calc
        _ = ∑ _m : M, s := by simp [Nat.card_eq_fintype_card]
        _ ≤ ∑ m : M, (T t m).card := sum_le_sum fun m _ => hs m
        _ = (univ.biUnion (T t)).card := (card_biUnion hd).symm
        _ ≤ _ := RepairIso.card_le_cube _
    by_contra! fail
    have progress (t : ℕ) : ∀ m, t+1 ≤ (T t m).card := by
      induction t with
      | zero =>
        intro m
        obtain ⟨x, hx⟩ := hne 0 m
        exact card_pos.mpr ⟨fun i => x (e.symm i), (memT 0 m _).mpr (by simpa using hx)⟩
      | succ t ih =>
        intro m
        obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (ih m)
        have hc := firstCut_count e f (p t) A (T (t+1) m) (r := r) (by
          intro x hx hits y hlen ht
          exact (memT (t+1) m _).mpr (by
            simpa using hclose t m _ ((memT t m _).mp (hA hx)) hits y hlen ht))
        have hφ (i : ℕ) : minNeighbourhood d (r-i) (t+1) ≤ (neighbourhood A (r-i)).card :=
          Nat.sInf_le ⟨A, hcard, rfl⟩
        have hsum := sum_le_sum (s := range (r+1)) (fun i _ => Nat.mul_le_mul_left (b.choose i) (hφ i))
        have hl := (fail (t+1) (by omega) (pack t (t+1) ih)).trans_le (hsum.trans hc)
        rw [mul_comm ((T (t+1) m).card), Nat.mul_lt_mul_left (by positivity)] at hl
        exact hl
    obtain ⟨m⟩ := hm
    have impossible := (progress (2 ^ d) m).trans (RepairIso.card_le_cube _)
    omega
  · haveI : IsEmpty M := not_nonempty_iff.mp hm
    refine ⟨2 ^ d, Nat.succ_le_of_lt (by positivity), by simp, ?_⟩
    have hφ (i : ℕ) : minNeighbourhood d (r-i) (2^d) ≤ 2^d := by
      unfold minNeighbourhood
      have hlow : 2^d ≤ (neighbourhood (univ : Finset (RepairPacking.Word d)) (r-i)).card := by
        rw [← card_word_finset d]
        exact card_le_card subset_neighbourhood
      exact Nat.sInf_le ⟨univ, card_word_finset d, (RepairIso.card_le_cube _).antisymm hlow⟩
    calc
      _ ≤ ∑ i ∈ range (r+1), b.choose i * 2^d := sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (hφ i)
      _ ≤ ∑ i ∈ range (b+1), b.choose i * 2^d :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
      _ = _ := by rw [← sum_mul, Nat.sum_range_choose]

/-- Lemma 2.2. The error tolerance is uniform in every admissible set size. -/
theorem eventually_minNeighbourhood_ratio {p : ℝ} (hp : 0 < p) (hh : p < 1/2)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ s, 1 ≤ s → s ≤ volume d ⌊p * (d : ℝ)⌋₊ →
      ((1-p)/p)^j - ε ≤ (minNeighbourhood d j s : ℝ) / s := by
  let a := (1-p)/p
  have ha : 1 < a := (lt_div_iff₀ hp).mpr (by linarith)
  have hcont : ContinuousAt (fun x : ℝ => x^j) a := by fun_prop
  have hnear : ∀ᶠ x in 𝓝 a, a^j - ε < x^j :=
    hcont.tendsto.eventually_const_lt (by linarith)
  obtain ⟨⟨lo, hi⟩, ⟨hlo, hhi⟩, hinterval⟩ := (nhds_basis_Ioo a).eventually_iff.mp hnear
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (max_lt ha hlo)
  have hq : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq₀
  have hqpow : a^j - ε < (q : ℝ)^j := hinterval ⟨
    (le_max_right _ _).trans_lt hq₀, hq₁.trans hhi⟩
  let k (d : ℕ) := ⌊p * (d : ℝ)⌋₊
  let r := max j 1
  have hkr := tendsto_relative_radius_add (tendsto_nat_floor_mul_div hp.le) r
  have hstep := tendsto_volume_succ_div hp hh hkr
  have hcap := tendsto_volume_add_div hp hh (tendsto_nat_floor_mul_div hp.le) r
  have hqcap : (q : ℝ)^r < a^r := pow_lt_pow_left₀ hq₁ (by linarith) (by simp [r])
  filter_upwards [hstep.eventually_const_lt hq₁, hcap.eventually_const_lt hqcap,
    hkr.eventually_lt_const (show p < 1 by linarith), eventually_gt_atTop (0 : ℕ)]
    with d hstep hcap hk hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hkd : k d + r ≤ d := by
    change (↑(k d + r) : ℝ) / d < 1 at hk
    exact_mod_cast ((div_lt_one hd').mp hk).le
  have hV (i : ℕ) : 0 < (volume d i : ℝ) := by exact_mod_cast sweep_volume_pos d i
  have hs₁ : q * volume d (k d+r) ≤ (volume d (k d+r+1) : ℚ) := by
    exact_mod_cast ((lt_div_iff₀ (hV _)).mp hstep).le
  have hs₂ : q^r * volume d (k d) ≤ (volume d (k d+r) : ℚ) := by
    exact_mod_cast ((lt_div_iff₀ (hV _)).mp hcap).le
  intro s hs hsk
  have hvol : s ≤ (univ : Finset (RepairPacking.Word d)).card := by
    rw [card_word_finset]
    exact hsk.trans (by
      rw [← card_ball (zero : RepairPacking.Word d) (k d)]
      exact RepairIso.card_le_cube _)
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq hvol
  obtain ⟨B, hB, hBmin⟩ := Nat.sInf_mem (s := {v | ∃ B : Finset (RepairPacking.Word d),
    B.card = s ∧ (neighbourhood B j).card = v}) ⟨_, A, hA, rfl⟩
  have hscaled := neighbourhood_scaled_up_to (by exact_mod_cast hq.le) hkd hs₁ hs₂
    (A := B) (hB.symm ▸ hsk) j (le_max_left _ _)
  have hscaled' : (q : ℝ)^j * (s : ℝ) ≤ (minNeighbourhood d j s : ℝ) := by
    rw [minNeighbourhood, ← hBmin, ← hB]
    exact_mod_cast hscaled
  exact hqpow.le.trans ((le_div_iff₀ (by exact_mod_cast (show 0 < s by omega))).mpr hscaled')

end Repair

namespace Repair

open Filter

/-- Proposition 2.3 in limsup form, using only the first-cut upper bound. -/
theorem first_cut_limsup {b r : ℕ} (hr : 0 < r) (hb : r < b) :
    limsup (fun n : ℕ => rate n (maxMessages n b r)) atTop ≤ sweepCapacity b r := by
  have low : ∀ᶠ n : ℕ in atTop, 0 ≤ rate n (maxMessages n b r) :=
    Eventually.of_forall fun n =>
      div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have bounded : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => rate n (maxMessages n b r)) :=
    ⟨sweepCapacity b r + 1, eventually_map.mpr
      ((eventually_maxMessages_rate_lt_sweepCapacity_add hr hb 1 zero_lt_one).mono
        fun _ h => h.le)⟩
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop low) bounded).2
  intro y hy
  simpa only [add_sub_cancel] using
    eventually_maxMessages_rate_lt_sweepCapacity_add hr hb (y-sweepCapacity b r) (sub_pos.mpr hy)

end Repair

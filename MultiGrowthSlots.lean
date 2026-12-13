import MultiRouteSets
import GrowthSlotsLoss
import Mathlib.Data.Set.Card

/-! Tag and flag slots at each level, and a relative radius with uniform routing slack. -/

namespace RepairMulti

open RepairPacking Filter Set
open scoped Topology

def slotsI (l b j : ℕ) : Set (Word l × Word b) :=
  {z | weight z.2 ≤ j ∨ z.1 ∈ tagI l j}

def slotsF (l b j : ℕ) : Set (Word l × Word b) :=
  {z | weight z.2 ≤ j ∨ z.1 ∈ tagF l j}

private theorem exists_weight {n k : ℕ} (hk : k ≤ n) : ∃ x : Word n, weight x = k := by
  have h := Nat.choose_pos hk
  rw [← card_layer] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

theorem slotsI_nonempty (l b j : ℕ) : (slotsI l b j).Nonempty := by
  refine ⟨(zero, zero), Or.inl ?_⟩
  simp [weight]

theorem slotsI_lt_slotsF {l b j : ℕ} (htag : 4 * j ≤ l) (hflag : j < b) :
    (slotsI l b j).ncard < (slotsF l b j).ncard := by
  obtain ⟨z, hz⟩ := exists_weight htag
  obtain ⟨f, hf⟩ := exists_weight (n := b) (k := b) le_rfl
  have hmem : (z, f) ∈ slotsF l b j := Or.inr (by rw [mem_tagF, hz]; omega)
  have hnot : (z, f) ∉ slotsI l b j := by
    change ¬ (weight f ≤ j ∨ z ∈ tagI l j)
    rw [mem_tagI, hf, hz]
    omega
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    exact hw.imp_right (fun hh => tagI_subset_tagF l j hh)
  · exact fun h => hnot (h ▸ hmem)

theorem slotsI_card_le (l b j : ℕ) : (slotsI l b j).ncard ≤ 2 ^ (l + b) := by
  calc
    _ ≤ (Set.univ : Set (Word l × Word b)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = _ := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi_const,
        Fintype.card_pi_const, Fintype.card_bool, pow_add]

private theorem ncard_product {α β : Type*} (S : Set α) (T : Set β) :
    (S ×ˢ T).ncard = S.ncard * T.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.prod S T), Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

theorem card_I_eq {m l b r : ℕ} (A : Layers m l b r) (j : ℕ) :
    (A.I j).ncard = (A.L j).card * (slotsI l b j).ncard := by
  let e := Equiv.prodAssoc (Word m) (Word l) (Word b)
  have h : A.I j = e.symm '' ((A.L j : Set (Word m)) ×ˢ slotsI l b j) := by
    rw [e.symm.image_eq_preimage]
    rfl
  rw [h, Set.ncard_image_of_injective _ e.symm.injective]
  simpa only [Set.ncard_coe_Finset] using
    ncard_product (A.L j : Set (Word m)) (slotsI l b j)

theorem card_F_eq {m l b r : ℕ} (A : Layers m l b r) (j : ℕ) :
    (A.F j).ncard = (A.K j).card * (slotsF l b j).ncard := by
  let e := Equiv.prodAssoc (Word m) (Word l) (Word b)
  have h : A.F j = e.symm '' ((A.K j : Set (Word m)) ×ˢ slotsF l b j) := by
    rw [e.symm.image_eq_preimage]
    rfl
  rw [h, Set.ncard_image_of_injective _ e.symm.injective]
  simpa only [Set.ncard_coe_Finset] using
    ncard_product (A.K j : Set (Word m)) (slotsF l b j)

/-- Binary entropy in nats is strictly below `log 2` to the left of the fair coin. -/
private theorem log_gap_pos {p : ℝ} (hp : 0 < p) (hhalf : p < 1 / 2) :
    0 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have hpu : 0 < 2 * p := by positivity
  have hqv : 0 < 2 * (1 - p) := by positivity
  have hu : 1 / (2 * p) ≠ 1 := by
    have h : (1 : ℝ) < 1 / (2 * p) := by rw [lt_div_iff₀ hpu, one_mul]; linarith
    exact h.ne'
  have hv : 1 / (2 * (1 - p)) ≠ 1 := by
    have h : (1 : ℝ) / (2 * (1 - p)) < 1 := by rw [div_lt_iff₀ hqv, one_mul]; linarith
    exact h.ne
  have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (one_div_pos.mpr hpu) hu) hp
  have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (one_div_pos.mpr hqv) hv) hq
  have hsum := add_lt_add h1 h2
  have hzero : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
    field_simp [hp.ne', hq.ne']
    ring
  rw [hzero, Real.log_div one_ne_zero hpu.ne', Real.log_div one_ne_zero hqv.ne', Real.log_one,
    Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hq.ne'] at hsum
  linarith only [hsum]

theorem exists_multi_volume_parameters (r : ℕ) :
    ∃ p R : ℝ, 0 < p ∧ p < 1 / 2 ∧ 0 < R ∧
      R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)) ∧
      ∀ j ≤ r, ((1 - p) / p) ^ (2 * r) * ((slotsI (4 * r + 2) (r + 1) j).ncard : ℝ) <
        ((slotsF (4 * r + 2) (r + 1) j).ncard : ℝ) := by
  let C : ℝ := 2 ^ ((4 * r + 2) + (r + 1))
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow : Tendsto (fun a : ℝ => a ^ (2 * r)) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).pow (2 * r)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hpow.eventually_lt_const (show 1 < 1 + 1 / C by linarith [one_div_pos.mpr hC]))
  let a : ℝ := 1 + δ / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have ha' : a ^ (2 * r) < 1 + 1 / C := by
    apply hball
    rw [Real.dist_eq, show a - 1 = δ / 2 by dsimp [a]; ring, abs_of_pos (by positivity)]
    linarith
  let p := 1 / (1 + a)
  have hpa : 0 < 1 + a := by linarith
  have hp : 0 < p := one_div_pos.mpr hpa
  have hhalf : p < 1 / 2 := by
    show 1 / (1 + a) < (1 : ℝ) / 2
    rw [div_lt_div_iff₀ hpa (by norm_num)]
    linarith
  have heq : (1 - p) / p = a := by
    apply (div_eq_iff hp.ne').2
    dsimp [p]
    field_simp [hpa.ne']
  let gap := Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p))
  let R := gap / (2 * Real.log 2)
  have hgap : 0 < gap := log_gap_pos hp hhalf
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < R := div_pos hgap (by positivity)
  have hrate : R * Real.log 2 < gap := by
    dsimp [R]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)]
    nlinarith only [mul_pos hgap hlog]
  refine ⟨p, R, hp, hhalf, hR, hrate, fun j hj => ?_⟩
  let I := (slotsI (4 * r + 2) (r + 1) j).ncard
  let F := (slotsF (4 * r + 2) (r + 1) j).ncard
  have hI : 0 < (I : ℝ) := by
    have hh : 0 < I := (Set.ncard_pos (Set.toFinite _)).mpr (slotsI_nonempty (4 * r + 2) (r + 1) j)
    exact_mod_cast hh
  have hIC : (I : ℝ) ≤ C := by
    dsimp [I, C]
    exact_mod_cast slotsI_card_le (4 * r + 2) (r + 1) j
  have hIF : (I : ℝ) + 1 ≤ F := by
    have h : I + 1 ≤ F := slotsI_lt_slotsF (by omega) (by omega)
    exact_mod_cast h
  rw [heq]
  change a ^ (2 * r) * (I : ℝ) < (F : ℝ)
  calc
    _ < (1 + 1 / C) * (I : ℝ) := mul_lt_mul_of_pos_right ha' hI
    _ ≤ (I : ℝ) + 1 := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      apply add_le_add_left
      exact (div_le_one hC).mpr hIC
    _ ≤ _ := hIF

end RepairMulti

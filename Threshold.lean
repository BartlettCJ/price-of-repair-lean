import MultiCircuit
import MultiGrowth
import Attainment

namespace Repair

open Filter

/-- Uniform positive rate at all sufficiently large physical widths. Each
width may use its own list, repeated unchanged in every interval. -/
def PositiveRate (b r : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ M, FixedStore n b r M ∧ a < rate n M

theorem FixedStore.weaken {n b r t M : ℕ} (h : FixedStore n b r M) (ht : t ≤ r) :
    FixedStore n b t M := by
  obtain ⟨D,F,fD,fF,d,f,hw,hb,p,S,ne,sep,step⟩ := h
  exact ⟨D,F,fD,fF,d,f,hw,hb,p,S,ne,sep,
    fun n i x hx hits y budget tr => step n i x hx hits y (budget.trans ht) tr⟩

theorem PositiveRate.weaken {b r t : ℕ} (h : PositiveRate b r) (ht : t ≤ r) :
    PositiveRate b t := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with n h
  obtain ⟨M,hM,q⟩ := h
  exact ⟨M,hM.weaken ht,q⟩

theorem one_more_suffices (r : ℕ) (hr : 1 ≤ r) : PositiveRate (r+1) r := by
  obtain ⟨R,hR,h⟩ := RepairMulti.eventually_positive_multi_volume r hr
  refine ⟨R/2,half_pos hR,extendWidths (c := 4*r+2+1+(r+1)) (half_lt_self hR) ?_⟩
  filter_upwards [h] with m hm
  obtain ⟨A,hA,h0,hd,hvol⟩ := hm
  exact RepairMulti.Family.circuit (A := A) ⟨hA,h0,hd,hvol⟩

/-- Exact threshold for every fixed positive interval budget. The converse
also holds for time-dependent schedules by CanStore.le_one_of_flags_le_budget. -/
theorem reset_threshold (b r : ℕ) (hr : 1 ≤ r) : PositiveRate b r ↔ r < b := by
  constructor
  · rintro ⟨a,hpos,hs⟩
    obtain ⟨n,M,hM,hq⟩ := hs.exists
    by_contra! h
    have small := hM.canStore.le_one_of_flags_le_budget hr h
    have hz : rate n M = 0 := by
      rcases (show M = 0 ∨ M = 1 by omega) with rfl|rfl <;> simp [rate]
    exact (not_lt_of_ge (le_of_eq hz)) (hpos.trans hq)
  · intro h
    have u := one_more_suffices (b-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at u
    exact u.weaken (by omega)

#print axioms reset_threshold
end Repair

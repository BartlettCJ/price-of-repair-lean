import OneWidth
import Attainment
import GrowthSlots
import CapacityLimit

/-! End-to-end rate in the two-reset register. The memory model uses
physical lists of primitive gates with adversarial flips at their cuts.
The lower construction has a fixed list per width. The upper bound
permits a different list in every interval. -/

namespace Repair
open Filter RepairPacking
open scoped Topology

theorem achievable (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M, FixedStore n 2 1 M ∧ capacity - ε < rate n M := by
  obtain ⟨p,R,hp,hhalf,hR,hlo,hhi⟩ := select_rate ε hε
  obtain ⟨K,hK,hs⟩ := eventually_one_flip_volume_slots hp hhalf hR hhi
  apply extendWidths (c := K + K + 4) hlo
  filter_upwards [hs] with m h
  obtain ⟨L,hs,hL,htrim,hI,hII⟩ := h
  rw [show m + (K + K + 4) = m + K + K + 4 by omega]
  exact finite_one_flip m K K _ _ L hK hs hL htrim hI hII

/-- The sharp limiting rate, with every physical wire counted. -/
theorem exact_capacity :
    Tendsto (fun n : ℕ => rate n (maxMessages n 2 1)) atTop (𝓝 capacity) :=
  tendsto_maxMessages_rate achievable

#print axioms achievable
#print axioms exact_capacity

end Repair

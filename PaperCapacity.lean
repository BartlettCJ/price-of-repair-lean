import PaperReadout
import SweepExact

namespace Repair

/-- Storage with a single gate list and a single decoder at every boundary. -/
def FixedReaderStore (n b r M : ℕ) : Prop :=
  ∃ (D F : Type) (_ : Finite D) (_ : Finite F) (d : DecidableEq D) (f : DecidableEq F),
    Nat.card D + b = n ∧ Nat.card F = b ∧ ∃ p, @ReadableFixed D F (Fin M) d f r p

theorem FixedReaderStore.toFixedStore {n b r M : ℕ} (h : FixedReaderStore n b r M) :
    FixedStore n b r M := by
  obtain ⟨D, F, hd, hf, d, f, hn, hb, p, enc, dec, good⟩ := h
  letI := d
  letI := f
  exact ⟨D, F, hd, hf, d, f, hn, hb, p,
    stores_iff_readable.mpr ⟨enc, fun _ => dec, good⟩⟩

end Repair

namespace Sweep

open Repair RepairPacking RepairMulti FaultLayers

variable {m b k l q lo hi r N : ℕ} {d : Fin N → Data m b}

private theorem finish_walk {a : Data m b} (v : a.Valid r) (sz : Sizes r k l q lo hi)
    {i n : ℕ} {x y : Point m b k l q} (h : i+n ≤ r)
    (hx : x ∈ region a r (done r k q) i)
    (walk : Walk (H (last r k q).c) n x y) : y ∈ region a r (done r k q) r := by
  have sh := (cleanup sz).toShift
  refine upF sh v h le_rfl ?_
  induction n generalizing y with
  | zero => cases walk; exact hx
  | succ n ih =>
    cases walk with
    | @step _ _ z w g e =>
      rw [← Nat.add_assoc]
      exact sh.grade v (by omega) (.inr rfl) (.inr rfl) id (ih (by omega) g) e

/-- The same sweep circuit has a single boundary reader. Its support
tests only the data and the clock weight. -/
theorem Family.readable_circuit (f : Family d r) (sz : Sizes r k l q lo hi)
    (room : ∀ i, (d i).Room r k l q lo hi) :
    FixedReaderStore (m+(b+k+l+q+1)) b r N := by
  classical
  obtain ⟨p, hp⟩ := sweep f sz room
  obtain ⟨hs, hu, hl, he⟩ := endpoints sz
  let support (i : Fin N) : Set (Bits (Retained m k l q)) :=
    {x | (observe (start (F := Fin b) x)).1.1 ∈ (d i).S ∧
      startW r k q ≤ weight (observe (start (F := Fin b) x)).2.1 ∧
      weight (observe (start (F := Fin b) x)).2.1 ≤ U r k q}
  have hd (x : Bits (Wire m b k l q)) :
      (observe (start (F := Fin b) (retain x))).1.1 = (observe x).1.1 := rfl
  have hv (x : Bits (Wire m b k l q)) :
      (observe (start (F := Fin b) (retain x))).2.1 = (observe x).2.1 := rfl
  refine ⟨Retained m k l q, Fin b, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_, p ++ complementGates m b k l q, ?_⟩
  · simp [Retained, TagCoord, Nat.card_eq_fintype_card]
    omega
  · simp [Nat.card_eq_fintype_card]
  apply readableFixed_of_supports support
  · intro i
    obtain ⟨a, ha⟩ := (f.valid i).nonempty
    obtain ⟨v, hweight⟩ := weight_word_exists (startW r k q) (hs.trans hu)
    let x : Bits (Wire m b k l q) := liftPoint ((a, zero), v, zero, zero) false
    refine ⟨retain x, ?_⟩
    change ((observe (start (retain x))).1.1 ∈ (d i).S ∧ _)
    rw [hd, hv, observe_liftPoint, hweight]
    exact ⟨ha, le_rfl, hs⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have inc (i) (a) (ha : a ∈ (d i).S) : (a,zero) ∈ (d i).G r :=
      (f.valid i).up (Nat.zero_le r) le_rfl
        ((f.valid i).subI 0 (Nat.zero_le r) ((f.valid i).initial a ha))
    exact Set.disjoint_left.mp (f.disjoint i j hij) (inc i _ hx.1) (inc j _ hy.1)
  · intro i x hx hits y hb tr
    have init : observe (start x) ∈ region (d i) r (clk r k q 0 0) 0 := by
      refine .inr (.inl ⟨trivial, ?_, ?_, ?_⟩)
      · simpa only [clk,Nat.zero_mul,Nat.add_zero,startW] using hx.2.1
      · simpa only [clk,Nat.mul_zero,Nat.add_zero] using hx.2.2
      · exact (f.valid i).initial _ hx.1
    obtain ⟨u,w,z,rfl,hp',hc⟩ := tr.split
    rw [List.length_append] at hb
    have mid := hp i 0 (start x) z u (by omega) init hp'
    obtain ⟨t,hw,hy⟩ := complement_trace (c := (last r k q).c) hc
    have endmem := finish_walk (f.valid i) sz (by omega : 0 + u.length + w.length ≤ r) mid hw
    change (observe (start (retain y))).1.1 ∈ (d i).S ∧
      startW r k q ≤ weight (observe (start (retain y))).2.1 ∧
      weight (observe (start (retain y))).2.1 ≤ U r k q
    rw [hd, hv]
    rcases endmem with ⟨h₁,h₂,h₃⟩ | ⟨h₁,_⟩ | ⟨h₁,_⟩
    · rw [hy, weight_complementV]
      refine ⟨(f.valid i).final _ h₃, ?_, ?_⟩
      · have := he t.2.2.2
        omega
      · rw [hl] at h₁
        unfold U
        omega
    · exact False.elim h₁
    · exact False.elim h₁

end Sweep

namespace Repair

open Filter
open scoped Topology

theorem maxMessages_eq_one_of_flags_le_budget {n b r : ℕ} (hr : 0 < r) (hb : b ≤ r)
    (hn : b ≤ n) : maxMessages n b r = 1 :=
  le_antisymm ((canStore_maxMessages hn).le_one_of_flags_le_budget hr hb)
    (fixedStore_one hn).canStore.le_maxMessages

theorem sweep_achievable_with_fixed_reader {b r : ℕ} (hr : 0 < r) (hb : r < b)
    {ρ : ℝ} (hρ : ρ < sweepCapacity b r) :
    ∀ᶠ n : ℕ in atTop, ∃ M, FixedReaderStore n b r M ∧ ρ ≤ rate n M := by
  obtain ⟨a,p,R,ha,halt,rfl,_,_,hR,hlo,hhi⟩ :=
    select_sweep_rate hr hb (sweepCapacity b r - ρ) (sub_pos.mpr hρ)
  rw [sub_sub_cancel] at hlo
  have hW := W_lt_two_pow_of_lt_alpha hr hb (zero_le_one.trans ha.le) halt
  obtain ⟨k,l,q,lo,hi,sz,h⟩ := Sweep.eventually_sweep_volume hr ha hW hR hhi
  let c := b+k+l+q+1
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and (eventual_rate hlo c))
  filter_upwards [eventually_ge_atTop (t+c)] with n hn
  obtain ⟨⟨d,hv,hd,room⟩, hrate⟩ := ht (n-c) (by omega)
  have hc := Sweep.Family.readable_circuit (d := d) ⟨hv,hd⟩ sz room
  have heq : n - c + c = n := Nat.sub_add_cancel (by omega)
  change FixedReaderStore (n-c+c) b r _ at hc
  rw [heq] at hc hrate
  exact ⟨_, hc, hrate.le⟩

/-- Theorem 1.1, including the exact finite zero-branch value and
the same reader at all boundaries in the positive branch. -/
theorem paper_exact_capacity (b : ℕ) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => rate n (maxMessages n b r)) atTop
      (𝓝 (if r < b then sweepCapacity b r else 0)) ∧
    (b ≤ r → ∀ n ≥ max 1 b, maxMessages n b r = 1) ∧
    (r < b → (∃! a : ℝ, 1 < a ∧ W b r a = (2 : ℝ)^b) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < sweepCapacity b r →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M, FixedReaderStore n b r M ∧ ρ ≤ rate n M) := by
  refine ⟨all_reset_capacity b hr, ?_, ?_⟩
  · intro hb n hn
    exact maxMessages_eq_one_of_flags_le_budget hr hb ((le_max_right ..).trans hn)
  · intro hb
    refine ⟨⟨sweepAlpha b r, sweepAlpha_spec hr hb, ?_⟩, ?_⟩
    · intro a ha
      exact sweepAlpha_unique hr hb ha.1 ha.2
    · intro ρ _ hρ
      exact eventually_atTop.mp (sweep_achievable_with_fixed_reader hr hb hρ)

/-- Corollary 1.2 expressed directly in terms of the capacity limit. -/
theorem least_positive_limit_budget {r : ℕ} (hr : 0 < r) :
    IsLeast {b : ℕ | ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ => rate n (maxMessages n b r)) atTop (𝓝 C)} (r+1) := by
  refine ⟨⟨sweepCapacity (r+1) r, sweepCapacity_pos hr (Nat.lt_succ_self r),
    sweep_exact_capacity hr (Nat.lt_succ_self r)⟩, ?_⟩
  rintro b ⟨C, hC, h⟩
  by_contra! hb
  have z := all_reset_capacity b hr
  rw [if_neg (by omega : ¬ r < b)] at z
  exact (ne_of_gt hC) (tendsto_nhds_unique h z)

end Repair

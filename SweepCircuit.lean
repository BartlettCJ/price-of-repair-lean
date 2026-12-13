import SweepCount
import SweepClock
import SweepRoute
import Capacity

/-! Compile all budget levels for every shift, then close the initial window
by complementing the clock register. The same list is used in every round. -/
namespace Sweep
open Repair RepairPacking RepairMulti FaultLayers

variable {m b k l q lo hi r N : ℕ} {d : Fin N → Data m b}

private theorem chain {n : ℕ} (p : ℕ → Frame q) (hn : 0 < n)
    (step : ∀ i < n, ∃ code : Gates (Wire m b k l q), Pass d r (p i) (p (i+1)) code) :
    ∃ code : Gates (Wire m b k l q), Pass d r (p 0) (p n) code := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact step 0 (Nat.lt_succ_self _)
    obtain ⟨a,ha⟩ := ih (by omega) (fun i hi => step i (by omega))
    obtain ⟨b,hb⟩ := step n (Nat.lt_succ_self _)
    exact ⟨_,ha.append hb⟩

theorem sweep (f : Family d r) (sz : Sizes r k l q lo hi)
    (room : ∀ i, (d i).Room r k l q lo hi) :
    ∃ code : Gates (Wire m b k l q), Pass d r (clk r k q 0 0) (done r k q) code := by
  have one {s t : Frame q} (h : Tick r k s t) :
      ∃ code : Gates (Wire m b k l q), Pass d r s t code := by
    apply pass_of_stages
    intro j hj
    have start : Executes (K := k) (l := l) d r s t j 1 :=
      executes_step h.toShift f hj (fun _ => Allowed.id) (implements_id _)
    obtain ⟨π,hπ,hm⟩ := f.batch hj start fun i =>
      route h.toShift f hj sz.lanes sz.groups (h.center sz) i
        (room_fits h.toShift (f.valid i) hj sz (room i) h.near h.width h.many)
    exact Family.advance h.toShift f hj hπ hm
  have row (u : ℕ) (hu : u < D r) :
      ∃ code : Gates (Wire m b k l q), Pass d r (clk r k q u 0) (clk r k q (u+1) 0) code := by
    rw [← clock_turn]
    exact chain (clk r k q u) (Nat.pow_pos (by decide : 0 < 2)) fun _ hi => one (tick sz hu hi)
  obtain ⟨p,hp⟩ := chain (fun u => clk r k q u 0) (by unfold D; omega : 0 < D r) row
  obtain ⟨c,hc⟩ := one (cleanup sz)
  exact ⟨_,hp.append hc⟩

private theorem finish {a : Data m b} (v : a.Valid r) (sz : Sizes r k l q lo hi)
    {i n : ℕ} {x y : Point m b k l q} (h : i+n ≤ r)
    (hx : x ∈ region a r (done r k q) i)
    (walk : Walk (H (last r k q).c) n x y) :
    y ∈ region a r (done r k q) r := by
  have sh := (cleanup sz).toShift
  refine upF sh v h le_rfl ?_
  induction n generalizing y with
  | zero => cases walk; exact hx
  | succ n ih =>
    cases walk with
    | @step _ _ z w g e =>
      rw [← Nat.add_assoc]
      exact sh.grade v (by omega) (.inr rfl) (.inr rfl) id (ih (by omega) g) e

theorem Family.circuit (f : Family d r) (sz : Sizes r k l q lo hi)
    (room : ∀ i, (d i).Room r k l q lo hi) :
    FixedStore (m + (b+k+l+q+1)) b r N := by
  classical
  obtain ⟨p,hp⟩ := sweep f sz room
  refine ⟨Retained m k l q, Fin b, inferInstance, inferInstance, inferInstance,
    inferInstance,?_,?_,p ++ complementGates m b k l q,?_⟩
  · simp [Retained,TagCoord,Nat.card_eq_fintype_card]
    omega
  · simp [Nat.card_eq_fintype_card]
  obtain ⟨hs,hu,hl,he⟩ := endpoints sz
  refine stores_of_sweep (lower := startW r k q) (upper := U r k q)
    (fun i => (d i).S) _ (fun i => (f.valid i).nonempty) ?_ ?_ ?_
  · have inc (i) (x) (hx : x ∈ (d i).S) : (x,zero) ∈ (d i).G r :=
      (f.valid i).up (Nat.zero_le r) le_rfl
        ((f.valid i).subI 0 (Nat.zero_le r) ((f.valid i).initial x hx))
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (f.disjoint i j hij) (inc i x hx) (inc j x hy)
  · obtain ⟨v,hv⟩ := weight_word_exists (startW r k q) (hs.trans hu)
    exact ⟨v,hv.ge,hv.le.trans hs⟩
  intro i x y hits tr hb hx hf hlow hhigh
  have init : observe x ∈ region (d i) r (clk r k q 0 0) 0 := by
    refine .inr (.inl ⟨trivial,?_,?_,?_⟩)
    · simpa only [clk,Nat.zero_mul,Nat.add_zero,startW] using hlow
    · simpa only [clk,Nat.mul_zero,Nat.add_zero] using hhigh
    · rw [show (observe x).1 = ((observe x).1.1,zero) by rw [← hf]]
      exact (f.valid i).initial _ hx
  obtain ⟨u,w,z,rfl,hp',hc⟩ := tr.split
  rw [List.length_append] at hb
  have mid := hp i 0 x z u (by omega) init hp'
  obtain ⟨t,hw,hy⟩ := complement_trace (c := (last r k q).c) hc
  have endmem := finish (f.valid i) sz (by omega : 0 + u.length + w.length ≤ r) mid hw
  rcases endmem with ⟨h₁,h₂,h₃⟩ | ⟨h₁,_⟩ | ⟨h₁,_⟩
  · rw [hy,weight_complementV]
    refine ⟨(f.valid i).final _ h₃,?_,?_⟩
    · have := he t.2.2.2
      omega
    · rw [hl] at h₁
      unfold U
      omega
  · exact False.elim h₁
  · exact False.elim h₁

#print axioms Family.circuit
end Sweep

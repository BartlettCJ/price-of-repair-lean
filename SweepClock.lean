import SweepFrames
import Mathlib.Data.Fintype.EquivFin

/-! A sweep uses D complete cycles, each with one pause per delay group.
Here we centre the input window at a convenient even width. Extra clearance
on either side is constant once the fault and reset budgets are fixed. -/
namespace Sweep
open RepairPacking

variable {r k l q lo hi u i : ℕ}

def L (r k q : ℕ) := k/2 - T r q/2
def U (r k q : ℕ) := k - L r k q
def startW (r k q : ℕ) := L r k q + E r + A r 0

noncomputable def number (q : ℕ) : Word q ≃ Fin (2^q) :=
  Fintype.equivFinOfCardEq (by simp [Word,Fintype.card_pi_const])

noncomputable def clk (r k q u i : ℕ) : Frame q where
  L := L r k q
  U := U r k q
  c := L r k q + E r + u*2^q + i
  p z := L r k q + E r + u*2^q + i - (u + if (number q z).val < i then 1 else 0)
  live := True

noncomputable def last (r k q : ℕ) : Frame q := clk r k q (D r) 0
noncomputable def done (r k q : ℕ) : Frame q where
  L := L r k q
  U := U r k q
  c := (last r k q).c + 1
  p z := (last r k q).p z + 1
  live := False

theorem clock_turn (r k q u : ℕ) : clk r k q u (2^q) = clk r k q (u+1) 0 := by
  have h (z : Word q) := (number q z).isLt
  simp [clk, Nat.add_mul, Nat.add_assoc,h]

structure Tick (r k : ℕ) (s t : Frame q)  : Prop extends Shift r s t where
  near : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q
  width : ∀ z, s.c ≤ s.p z + D r
  many : (t.live → 2^q-1 ≤ {z : Word q | t.p z = s.p z+1}.ncard) ∧
         (¬t.live → 2^q ≤ {z : Word q | t.p z = s.p z+1}.ncard)

theorem Tick.center {s t : Frame q} (d : Tick r k s t) (sz : Sizes r k l q lo hi) :
    s.c+1 ≤ k := by
  have := (d.near zero).2
  have h := sz.big
  have hp : 0 < T r q := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by unfold D; omega)
  omega

theorem sizes_arith (sz : Sizes r k l q lo hi) :
    D r ≤ T r q ∧ L r k q + T r q ≤ U r k q ∧ U r k q ≤ L r k q + T r q + 1 ∧
    U r k q ≤ k ∧ 2 ≤ 2^q := by
  have h := sz.big
  have e := sz.even
  have p : 2 ≤ 2^q := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) sz.groups
  have ht : D r ≤ T r q := Nat.le_mul_of_pos_left _ (by omega : 0 < 2^q)
  have ev : T r q % 2 = 0 := by
    rw [T,Nat.mul_mod,show D r % 2 = 0 by unfold D A; omega]
    simp
  unfold U L
  omega

theorem endpoints (sz : Sizes r k l q lo hi) :
    startW r k q ≤ U r k q ∧ U r k q ≤ k ∧
    (done r k q).L = L r k q ∧
    ∀ z, (done r k q).p z - A r r + startW r k q ≤ k := by
  obtain ⟨ht,hl,hu,hk,_⟩ := sizes_arith sz
  have hc : (D r)*2^q = T r q := Nat.mul_comm _ _
  have hd : D r = 2*E r + A r 0 + 10 := rfl
  have hu' : L r k q + U r k q = k := by unfold U L; omega
  refine ⟨by unfold startW; omega,hk,rfl,fun z => ?_⟩
  simp only [done,last,clk,Nat.not_lt_zero,if_false,hc,startW]
  omega

theorem tick (sz : Sizes r k l q lo hi) (hu : u < D r) (hi' : i < 2^q) :
    Tick r k (clk r k q u i) (clk r k q u (i+1)) := by
  obtain ⟨ht,_,_,_,p⟩ := sizes_arith sz
  have hL : L r k q ≤ k/2 ∧ k/2 ≤ L r k q + T r q := by unfold L; omega
  have hE : E r = B r r + 8*r + 10 := rfl
  have hD : D r = 2*E r + A r 0 + 10 := rfl
  have au : u ≤ u*2^q := Nat.le_mul_of_pos_right _ (by omega)
  have bu : u*2^q + 2^q ≤ T r q := by
    rw [T, Nat.mul_comm (2^q), ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hu
  have adv (z : Word q) (hz : (number q z).val ≠ i) :
      (clk r k q u (i+1)).p z = (clk r k q u i).p z + 1 := by
    simp only [clk]
    split_ifs <;> omega
  have many : 2^q-1 ≤ {z : Word q | (clk r k q u (i+1)).p z = (clk r k q u i).p z+1}.ncard := by
    let x := (number q).symm ⟨i,hi'⟩
    have sub : (Set.univ \ {x} : Set (Word q)) ⊆
        {z : Word q | (clk r k q u (i+1)).p z = (clk r k q u i).p z+1} := by
      intro z hz
      apply adv
      intro eq
      exact hz.2 ((number q).eq_symm_apply.mpr (Fin.ext eq))
    have hle := Set.ncard_le_ncard sub
    rw [Set.ncard_diff (Set.subset_univ _), Set.ncard_singleton, Set.ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_pi_const,Fintype.card_bool] at hle
    exact hle
  refine ⟨⟨trivial,?_,rfl,rfl,?_,?_,?_,?_,?_,fun h => (h trivial).elim,
      fun h => (h trivial).elim⟩,?_,?_,⟨fun _ => many,fun h => (h trivial).elim⟩⟩
  all_goals intros; simp only [clk]; try split_ifs
  all_goals omega

theorem cleanup (sz : Sizes r k l q lo hi) : Tick r k (last r k q) (done r k q) := by
  obtain ⟨ht,hl,hu,_,p⟩ := sizes_arith sz
  have hL : L r k q ≤ k/2 ∧ k/2 ≤ L r k q + T r q := by unfold L; omega
  have hE : E r = B r r + 8*r + 10 := rfl
  have hD : D r = 2*E r + A r 0 + 10 := rfl
  have hc : (D r)*2^q = T r q := Nat.mul_comm _ _
  refine ⟨⟨trivial,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,fun _ _ => rfl⟩,
    ?_,?_,⟨fun h => False.elim h,?_⟩⟩
  all_goals intros; simp [done,last,clk,hc, Nat.card_eq_fintype_card,Set.ncard_univ,
    Word,Fintype.card_pi_const] <;> omega

end Sweep

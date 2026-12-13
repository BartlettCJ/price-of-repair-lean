import TagRouting

namespace RepairCircuits

open Equiv

/-- Lemma 4.3. Here `P` is the double address swap and `J` the
tag swap to the spare tag in the first fibre. Juxtaposition composes
permutations right to left. -/
theorem isolate_address_swap {A T : Type} [DecidableEq A] [DecidableEq T]
    {a b : A} {u v w : T} (hab : a ≠ b) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let P := swap (a,u) (b,u) * swap (a,v) (b,v)
    let J := swap (a,u) (a,w)
    J * (P * J * P) * J = swap (a,u) (b,u) := by
  dsimp only
  let X := swap (a,u) (b,u)
  let Y := swap (a,v) (b,v)
  let P := X * Y
  let J := swap (a,u) (a,w)
  change J * (P * J * P) * J = _
  have hdisj : X.Disjoint Y := by
    intro z
    by_cases hz : z.2 = u
    · right
      apply swap_apply_of_ne_of_ne <;>
        intro h <;> exact huv (hz.symm.trans (congrArg Prod.snd h))
    · left
      apply swap_apply_of_ne_of_ne <;>
        intro h <;> exact hz (congrArg Prod.snd h)
  have hinv : P⁻¹ = P := by
    simp only [P, X, Y, mul_inv_rev, swap_inv]
    exact hdisj.commute.eq.symm
  have hPa : P (a,u) = (b,u) := by
    have hY : Y (a,u) = (a,u) := swap_apply_of_ne_of_ne
      (fun h => huv (congrArg Prod.snd h)) (fun h => huv (congrArg Prod.snd h))
    rw [show P = X * Y from rfl, Perm.mul_apply, hY]
    exact swap_apply_left _ _
  have hPw : P (a,w) = (a,w) := by
    have hY : Y (a,w) = (a,w) := swap_apply_of_ne_of_ne
      (fun h => hvw (congrArg Prod.snd h).symm) (fun h => hvw (congrArg Prod.snd h).symm)
    rw [show P = X * Y from rfl, Perm.mul_apply, hY]
    exact swap_apply_of_ne_of_ne
      (fun h => huw (congrArg Prod.snd h).symm) (fun h => huw (congrArg Prod.snd h).symm)
  have hJb : J (b,u) = (b,u) := by
    exact swap_apply_of_ne_of_ne
      (fun h => hab (congrArg Prod.fst h).symm) (fun h => hab (congrArg Prod.fst h).symm)
  have hJw : J (a,w) = (a,u) := swap_apply_right _ _
  calc
    J * (P * J * P) * J = J * swap (b,u) (a,w) * J := by
      rw [← hPa, ← hPw, swap_apply_apply, hinv]
    _ = J * swap (b,u) (a,w) * J⁻¹ := by rw [show J⁻¹ = J from swap_inv _ _]
    _ = swap (b,u) (a,u) := by rw [← swap_apply_apply, hJb, hJw]
    _ = _ := swap_comm _ _

end RepairCircuits

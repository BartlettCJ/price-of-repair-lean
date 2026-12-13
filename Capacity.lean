import MemoryLower
import MemoryUpper
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Repair

/-- Storage on `n` physical wires under a possibly time-dependent schedule. -/
def CanStore (n b r M : ℕ) : Prop :=
  ∃ (D F : Type) (_ : Finite D) (_ : Finite F) (d : DecidableEq D) (f : DecidableEq F),
    Nat.card D + b = n ∧ Nat.card F = b ∧ ∃ p, @Stores D F (Fin M) d f r p

/-- Storage with the same circuit in every interval. -/
def FixedStore (n b r M : ℕ) : Prop :=
  ∃ (D F : Type) (_ : Finite D) (_ : Finite F) (d : DecidableEq D) (f : DecidableEq F),
    Nat.card D + b = n ∧ Nat.card F = b ∧ ∃ p, @Stores D F (Fin M) d f r (fun _ => p)

theorem FixedStore.canStore {n b r M : ℕ} (h : FixedStore n b r M) : CanStore n b r M := by
  obtain ⟨D, F, fD, fF, d, f, hn, hb, p, hs⟩ := h
  exact ⟨D, F, fD, fF, d, f, hn, hb, fun _ => p, hs⟩

/-- The optimal asymptotic rate for two reset bits and one allowed flip. -/
noncomputable def capacity : ℝ :=
  1 + ((1/3 : ℝ) * Real.log (1/3) + (1-1/3) * Real.log (1-1/3)) / Real.log 2

/-- Logarithm to base two of the message count, per physical wire. -/
noncomputable def rate (n M : ℕ) : ℝ := Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)

theorem CanStore.le_one_of_flags_le_budget {n b r M : ℕ} (h : CanStore n b r M)
    (h1 : 1 ≤ r) (hb : b ≤ r) : M ≤ 1 := by
  obtain ⟨D, F, fD, fF, d, f, _, hF, p, hs⟩ := h
  letI := fD
  letI := fF
  letI := d
  letI := f
  haveI := hs.subsingleton_of_flags_le_budget h1 (hF.symm ▸ hb)
  simpa using (Fintype.card_le_one_iff_subsingleton (α := Fin M)).mpr inferInstance

end Repair

#print axioms Repair.CanStore.le_one_of_flags_le_budget

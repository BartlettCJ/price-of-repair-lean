import MemoryAttack
import FlagLower
import Mathlib.SetTheory.Cardinal.Finite

namespace Repair

variable {D F M : Type} [DecidableEq D] [DecidableEq F] [Finite D] [Finite F]

/-- When the fault budget can set all reset bits, no two messages survive
indefinitely. The budget must also allow a hit on a retained wire. -/
theorem Stores.subsingleton_of_flags_le_budget {r : ℕ} {p : ℕ → Gates (D ⊕ F)}
    (hStore : Stores D F M r p) (h1 : 1 ≤ r) (hFlags : Nat.card F ≤ r) : Subsingleton M := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite F
  obtain ⟨S, hne, hdisj, hclosed⟩ := hStore
  let zero : Bits F := fun _ => false
  let A (t : ℕ) (m : M) : Finset (Bits D) := Finset.univ.filter (· ∈ S t m)
  have hA (t m x) : x ∈ A t m ↔ x ∈ S t m := by simp [A]
  have hAne (t m) : (A t m).Nonempty := by
    obtain ⟨x, hx⟩ := hne t m
    exact ⟨x, (hA t m x).mpr hx⟩
  let P (t : ℕ) (z : Bits D × Bits F) : Bits D × Bits F :=
    splitWord (run (p t) (splitWord.symm z))
  have hinj (t) : Function.Injective (P t) :=
    splitWord.injective.comp ((run_injective (p t)).comp splitWord.symm.injective)
  have step (m) (t) : FlagLower.Step zero (P t) (A t m) (A (t+1) m) := by
    intro x hx z hz
    apply (hA (t+1) m _).mpr
    rcases hz with he | ⟨he, i, hi⟩
    · let flags : F ↪ D ⊕ F := ⟨Sum.inr, Sum.inr_injective⟩
      let I := (Finset.univ : Finset F).map flags
      have agree (j : D ⊕ F) (hj : j ∉ I) :
          start (F := F) x j = splitWord.symm z j := by
        cases j with
        | inl j => exact congrFun he.symm j
        | inr j => exact (hj (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
      obtain ⟨l, hl, htr⟩ := firstCutTrace (p t) I _ _ agree
      have hI : I.card = Nat.card F := by simp [I, Nat.card_eq_fintype_card]
      have hBudget : I.card ≤ r := hI ▸ hFlags
      exact hclosed t m x ((hA t m x).mp hx) l _ (hl.trans hBudget) htr
    · obtain ⟨l, hl, htr⟩ := firstCutRetained (F := F) (p t) hi
      have hjoin : splitWord.symm z = start z.1 := by
        cases z with
        | mk a f =>
          change f = zero at he
          subst f
          rfl
      change retain (run (p t) (splitWord.symm z)) ∈ S (t+1) m
      rw [hjoin]
      exact hclosed t m x ((hA t m x).mp hx) l _ (hl.trans h1) htr
  refine ⟨fun a b => ?_⟩
  by_contra hab
  have sep (t) : Disjoint (A t a) (A t b) :=
    Finset.disjoint_left.mpr fun x ha hb =>
      Set.disjoint_left.mp (hdisj t hab) ((hA t a x).mp ha) ((hA t b x).mp hb)
  exact FlagLower.no_full_flag_attack zero P hinj (fun t => A t a) (fun t => A t b)
    (hAne 0 a) (hAne 0 b) (step a) (step b) sep

end Repair

#print axioms Repair.Stores.subsingleton_of_flags_le_budget

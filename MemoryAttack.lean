import Memory
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace Repair

variable {D F ι : Type} [DecidableEq D] [DecidableEq F] [DecidableEq ι]

/-- Decompose a physical word into its retained coordinates and reset flags. -/
def splitWord : Bits (D ⊕ F) ≃ Bits D × Bits F where
  toFun s := (retain s, fun i => s (.inr i))
  invFun z := Sum.elim z.1 z.2
  left_inv s := funext fun i => by cases i <;> rfl
  right_inv z := rfl

private theorem act_involution (g : Gate ι) : Function.Involutive (act g) := by
  intro s
  have hctrl (i) (hi : i ∈ g.controls) : act g s i = s i :=
    toggle_ne (i := i) (t := g.target) (fun h => g.separate (h ▸ hi)) _ _
  have hall : g.controls.all (act g s) = g.controls.all s := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun h i hi => (hctrl i hi).symm.trans (h i hi),
      fun h i hi => (hctrl i hi).trans (h i hi)⟩
  change toggle g.target (g.controls.all (act g s)) (act g s) = s
  rw [hall]
  funext i
  by_cases hi : i = g.target
  · subst i
    unfold act
    simp only [toggle_at]
    cases s g.target <;> cases (g.controls.all s) <;> rfl
  · simp [act, hi]

/-- Every fault-free physical circuit is injective. -/
theorem run_injective (p : Gates ι) : Function.Injective (run p) := by
  induction p with
  | nil => exact Function.injective_id
  | cons g p ih => exact ih.comp (act_involution g).injective

/-- At the first cut, the adversary can set arbitrary values on a specified
set of wires with at most one hit per wire. -/
theorem firstCutTrace (p : Gates ι) (I : Finset ι) (u v : Bits ι)
    (h : ∀ i ∉ I, u i = v i) : ∃ l, l.length ≤ I.card ∧ Trace p u l (run p v) := by
  induction I using Finset.induction_on generalizing u with
  | empty =>
    have huv : u = v := funext fun i => h i (Finset.not_mem_empty i)
    subst u
    exact ⟨[], Nat.zero_le _, clean p v⟩
  | @insert i I hi ih =>
    by_cases hui : u i = v i
    · have hI (j) (hj : j ∉ I) : u j = v j := by
        by_cases hji : j = i
        · simpa [hji] using hui
        · exact h j (by simp [hji, hj])
      obtain ⟨l, hl, tr⟩ := ih u hI
      exact ⟨l, hl.trans (Finset.card_le_card (Finset.subset_insert _ _)), tr⟩
    · let w := toggle i true u
      have hI (j) (hj : j ∉ I) : w j = v j := by
        by_cases hji : j = i
        · subst j
          dsimp [w]
          rw [toggle_at]
          cases hu : u i <;> cases hv : v i <;> simp_all
        · exact (toggle_ne hji _ _).trans (h j (by simp [hji, hj]))
      obtain ⟨l, hl, tr⟩ := ih w hI
      exact ⟨i::l, by simpa [Finset.card_insert_of_not_mem hi] using Nat.succ_le_succ hl, .hit i tr⟩

/-- First-cut attacks on one retained wire, allowing no hit when the two
specified values on that wire coincide. -/
theorem firstCutRetained (p : Gates (D ⊕ F)) {x y : Bits D} {i : D}
    (h : ∀ j, j ≠ i → x j = y j) :
    ∃ l, l.length ≤ 1 ∧ Trace p (start (F := F) x) l (run p (start y)) := by
  obtain ⟨l, hl, ht⟩ := firstCutTrace p {Sum.inl i} (start (F := F) x) (start y) (by
    intro j hj
    cases j with
    | inl j => exact h j (by simpa using hj)
    | inr j => rfl)
  exact ⟨l, by simpa using hl, ht⟩

end Repair

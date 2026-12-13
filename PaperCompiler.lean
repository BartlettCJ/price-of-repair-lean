import Compiler

namespace Repair

variable {ι : Type} [DecidableEq ι]

private theorem run_flips (l : List ι) (hl : l.Nodup) (s : Bits ι) (j : ι) :
    run (l.map flipGate) s j = if j ∈ l then !s j else s j := by
  induction l generalizing s with
  | nil => simp [run]
  | cons i l ih =>
    obtain ⟨hi, hnodup⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, run, ih hnodup]
    by_cases eq : j = i
    · subst j
      simp [hi, act, flipGate, toggle]
    · simp [eq, act, flipGate, toggle]

/-- Lemma 4.1. Negative controls are complemented at the two ends,
and every main gate targets one of the two working wires. -/
theorem paper_controlled_toggle (t u : ι) (c : List ι) (v : Bits ι)
    (htu : t ≠ u) (ht : t ∉ c) (hu : u ∉ c) (hc : c.Nodup) :
    ∃ main : Gates ι,
      (∀ g ∈ main, (g.target = t ∨ g.target = u) ∧
        (∀ j ∈ g.controls, j = t ∨ j = u ∨ j ∈ c)) ∧
      ∀ s, let flank := (c.filter (fun i => !v i)).map flipGate
           run (flank ++ main ++ flank) s = toggle t (satisfies c v s) s := by
  obtain ⟨main, hm, frame⟩ := compile_positive t u c htu ht hu
  refine ⟨main, fun g hg => ⟨frame g hg, (hm.disc g hg).2⟩, ?_⟩
  intro s
  let neg := c.filter (fun i => !v i)
  let flank := neg.map flipGate
  have hn := hc.filter (fun i => !v i)
  have memNeg (i : ι) : i ∈ neg ↔ i ∈ c ∧ v i = false := by simp [neg]
  have nT : t ∉ neg := fun h => ht ((memNeg t).mp h).1
  have hs : satisfies c (fun _ => true) (run flank s) = satisfies c v s := by
    apply Bool.eq_iff_iff.mpr
    simp only [satisfies, List.all_eq_true, beq_iff_eq]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [show run flank s i = if i ∈ neg then !s i else s i from run_flips neg hn s i]
    cases he : v i <;> cases hv : s i <;> simp [memNeg, hi, he, hv]
  change run (flank ++ main ++ flank) s = _
  rw [run_append, run_append, hm.ideal, hs]
  funext j
  have hrun (x : Bits ι) : run flank x j = if j ∈ neg then !x j else x j :=
    run_flips neg hn x j
  rw [hrun]
  by_cases hj : j = t
  · subst j
    simp [nT, hrun, toggle]
  · by_cases hm : j ∈ neg <;> simp [hm, hj, hrun, toggle]

end Repair

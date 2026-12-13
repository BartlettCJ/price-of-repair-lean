import OneExec
import Register

namespace RepairOne.Regions
open Repair RepairCircuits
variable {A K X M : Type} [Finite A] [Finite K] [Nonempty K] [Finite M] [Finite X]
    [DecidableEq A] [DecidableEq K]
    {r : Regions X (Tags K) M} {R : X → X → Prop}

/-- A finite set certificate yields one actual gate list, independent of
the stored message, that can be run indefinitely. -/
theorem Feasible.circuit (f : r.Feasible R) (e : Bits A ≃ X) (he : Layout.Respects R e) :
    ∃ p, Stores (Retained A K) Bool M 1 (fun _ => p) := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite K
  let l := firstWires (A := A) (K := K)
  let d := secondWires (A := A) (K := K)
  obtain ⟨p,π,a,pack⟩ := f.first l (extra e) (extra_step he)
  obtain ⟨q,σ,b,place⟩ := f.second d (extra (extra e)) (extra_step (extra_step he))
  let S := fun m => {x : Bits (Retained A K) | extract e x ∈ r.S m}
  refine ⟨p ++ q,Stores.ofFixed S ?_ ?_ ?_⟩
  · intro m
    obtain ⟨z,hz⟩ := f.nonempty m
    refine ⟨Sum.elim (e.symm z) (fun _ => false),?_⟩
    change e (e.symm z) ∈ r.S m
    simpa using hz
  · intro i j ne
    exact Set.disjoint_left.mpr fun x hi hj => Set.disjoint_left.mp (f.separate i j ne)
      (f.N1S_N2S i (f.S_N1S i hi)) (f.N1S_N2S j (f.S_N1S j hj))
  intro m x hx hits y budget tr
  let s : Bits (Register A K) := start x
  have startC : l.view (extra e) s ∈ r.cleanI m :=
    (r.mem_cleanI ..).mpr ⟨hx,rfl⟩
  have cleanTube : l.view (extra e) s ∈ r.tube m := Or.inl startC.1
  have hq := a.quiet _ guardOutside
  have cleanResult : l.view (extra e) (run p s) ∈ r.packedI m := by
    rw [a.ideal]; exact pack m startC
  have guardZero : run p s guardWire = false := hq.2.2 s
  have ready : d.view (extra (extra e)) (run p s) ∈ r.ready m := by
    rw [read_first] at cleanResult
    obtain ⟨h,w⟩ := (r.mem_packedI ..).mp cleanResult
    exact ⟨h,guardZero,w⟩
  have final (y : Bits (Register A K)) (hy : d.view (extra (extra e)) y ∈ r.V m) :
      retain y ∈ S m := (r.mem_V ..).mp hy
  have finish (u : Bits (Register A K)) (hu : d.view (extra (extra e)) u ∈ r.U m) :
      retain (run q u) ∈ S m := by
    apply final; rw [b.ideal]; exact place m hu
  cases hits with
  | nil =>
    rw [tr.clean_eq,run_append]
    exact finish _ (r.F_subset_U f.toValid _ (f.insideII m ready))
  | cons i is =>
    have e0 : is = [] := by simpa using budget
    subst is
    rcases tr.one i with ⟨z,hit,rfl⟩ | hit
    · apply finish
      rw [read_second]
      by_cases hi : i = guardWire
      · subst i
        have eq := guard_agree e a.quiet hit
        have hz : l.view (extra e) z ∈ r.packedI m := eq.symm ▸ cleanResult
        rw [read_first] at hz
        have hB := ((r.mem_packedI ..).mp hz).1
        cases g : z guardWire with
        | false =>
          apply r.F_subset_U f.toValid
          exact (r.mem_F ..).mpr (f.B_N1B m hB)
        | true => exact (r.mem_U_true ..).mpr hB
      · have hg : z guardWire = false :=
          (hit.passive hq.2.1 (by simp [Ne.symm hi]) s rfl).trans guardZero
        rw [hg]
        exact a.disturbed hit m cleanTube
    · exact final _ (r.F_subset_V f.toValid m (b.disturbed hit m ready))

#print axioms Feasible.circuit
end RepairOne.Regions

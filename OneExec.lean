import OneSafety

namespace RepairOne.Regions
open Repair RepairCircuits Equiv
variable {X K M A ι : Type} [Finite ι] [Finite K] [Nonempty K] [Finite M] [Finite A]
    [Finite X] [DecidableEq ι] [DecidableEq A] [DecidableEq K]
    {r : Regions X (Tags K) M} {R : X → X → Prop}

theorem Feasible.first (f : r.Feasible R) (L : Layout ι A K) (e : Bits A ≃ AddressI X)
    (he : Layout.Respects (ProductEdge R Ne) e) :
    ∃ p π, L.Safe e r.tube r.shaken π p ∧
      ∀ i, Set.MapsTo π (r.cleanI i) (r.packedI i) := by
  classical
  letI := Fintype.ofFinite M
  letI := Fintype.ofFinite K
  have one (i : M) : ∃ p π, L.Safe e r.tube r.shaken π p ∧
      Fixes (r.stageI i) π ∧ Set.MapsTo π (r.cleanI i) (r.packedI i) := by
    obtain ⟨π,hπ,hc⟩ := r.pack_stageI f.toValid i (f.roomI i)
    obtain ⟨p,hp⟩ := L.compilePerm e he (r.stageI_connected f.toValid R i (f.outer i))
      (fun m => (f.invI i m).1) (fun m => (f.invI i m).2) f.absorbI (π := π) hπ
    exact ⟨p,π,hp,hπ,hc⟩
  have aux (s : Finset M) :
      ∃ p π, L.Safe e r.tube r.shaken π p ∧
        (∀ i, Set.MapsTo π (r.tube i) (r.tube i)) ∧
        (∀ i ∈ s, Set.MapsTo π (r.cleanI i) (r.packedI i)) ∧
        ∀ i ∉ s, ∀ z ∈ r.tube i, π z = z := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨[],1,Layout.fromOp he f.absorbI L.noGates (fun _ => rfl),
        fun _ _ hz => hz,by simp,fun _ _ _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨p,π,a,g,h,k⟩ := ih
      obtain ⟨q,σ,b,j,u⟩ := one i
      have untouched (m) (hne : i ≠ m) (z) (hz : z ∈ r.tube m) : σ z = z :=
        j z (fun e => Set.disjoint_left.mp (r.stageI_disjoint f.toValid i m hne) e hz)
      refine ⟨p ++ q,σ * π,a.append b g (fun m => j.maps (f.invI i m).2),
        fun m => (j.maps (f.invI i m).1).comp (g m),?_,?_⟩
      · intro m hm z hz
        have ht : z ∈ r.tube m := Or.inl hz.1
        rw [Perm.mul_apply]
        rcases Finset.mem_insert.mp hm with eq | hs
        · subst m; rw [k i hi z ht]; exact u hz
        · have ne : i ≠ m := fun e => hi (e.symm ▸ hs)
          rw [untouched m ne _ (g m ht)]
          exact h m hs hz
      · intro m hm z hz
        simp only [Finset.mem_insert,not_or] at hm
        rw [Perm.mul_apply,k m hm.2 z hz,untouched m (Ne.symm hm.1) z hz]
  obtain ⟨p,π,h,_,g,_⟩ := aux Finset.univ
  exact ⟨_,_,h,fun i => g i (Finset.mem_univ i)⟩

omit [Finite M] in
theorem Feasible.second (f : r.Feasible R) (L : Layout ι A K) (e : Bits A ≃ AddressII X)
    (he : Layout.Respects (ProductEdge (ProductEdge R Ne) Ne) e) :
    ∃ p π, L.Safe e r.ready r.F π p ∧ ∀ i, Set.MapsTo π (r.U i) (r.V i) := by
  letI := Fintype.ofFinite K
  obtain ⟨π,hπ,hu⟩ := r.pack_stageII f.toValid f.roomII
  obtain ⟨p,hp⟩ := L.compilePerm e he (r.unprotected_connected f.toValid R f.escape)
    (fun m => (f.invII m).1) (fun m => (f.invII m).2) f.absorbII (π := π) hπ
  exact ⟨p,π,hp,hu⟩

end RepairOne.Regions

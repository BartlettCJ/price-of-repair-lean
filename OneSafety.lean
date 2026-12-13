import OneSets
import RouteProof

namespace RepairOne.Regions
open Repair RepairCircuits Relation
variable {X K M : Type} (r : Regions X (Tags K) M)

def connected (R : X → X → Prop) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ R u v) x y

/-- All hypotheses of the finite two-flag construction. Neighbourhoods
may be overapproximations, subject to the separation and slot counts. -/
structure Feasible (R : X → X → Prop) : Prop extends r.Valid where
  special : ∀ w, w ∈ r.bad ↔ rare w
  nonempty : ∀ m, (r.S m).Nonempty
  outer : ∀ m, connected R (r.S m)
  escape : connected R r.outsideB
  stepB : ∀ m x y, x ∈ r.B m → Close R x y → y ∈ r.N1B m
  stepS : ∀ m x y, x ∈ r.S m → Close R x y → y ∈ r.N1S m
  stepN : ∀ m x y, x ∈ r.N1S m → Close R x y → y ∈ r.N2S m
  roomI : ∀ m, (r.S m).ncard * Nat.card (Tags K) ≤ (r.B m).ncard * 2 * (r.badᶜ).ncard
  roomII : ∀ m, ((r.N1S m).ncard + (r.S m).ncard) * (r.badᶜ).ncard +
      2 * (r.N2S m).ncard * r.bad.ncard + 2 * (r.B m).ncard * Nat.card (Tags K) ≤
      4 * (r.S m).ncard * Nat.card (Tags K)

def clear (z : StateI X (Tags K)) : StateII X (Tags K) := ((z.1,false),z.2)
def tube (m : M) : Set (StateI X (Tags K)) := {z | z.1 ∈ r.stageI m}
def shaken (m : M) : Set (StateI X (Tags K)) := {z | clear z ∈ r.U m}
def ready (m : M) : Set (StateII X (Tags K)) :=
  {z | z.1.1.1 ∈ r.B m ∧ z.1.2 = false ∧ z.2 ∉ r.bad}

variable {r} {R : X → X → Prop}

theorem step_fst {Y : Type} {x y : X × Y} {Q : Y → Y → Prop}
    (h : Close (ProductEdge R Q) x y) : Close R x.1 y.1 := by
  rcases h with rfl | ⟨e,_⟩ | ⟨e,_⟩
  · exact .inl rfl
  · exact .inr e
  · exact .inl e

theorem step_changed {Y : Type} {x y : X × Y} {Q : Y → Y → Prop}
    (h : Close (ProductEdge R Q) x y) (ne : x.2 ≠ y.2) : x.1 = y.1 := by
  rcases h with h | ⟨_,e⟩ | ⟨e,_⟩
  · exact congrArg Prod.fst h
  · exact (ne e).elim
  · exact e

theorem Feasible.absorbI (f : r.Feasible R) :
    Layout.Absorbs (ProductEdge R Ne) r.tube r.shaken := by
  rintro m ⟨⟨x,h⟩,w⟩ ⟨⟨y,k⟩,v⟩ hx hit
  have st : (x,h) ∈ r.stageI m := hx
  have xs : x ∈ r.S m := r.stageI_data f.toValid st
  change (((y,k),false),v) ∈ r.U m
  rw [r.mem_U_false]
  rcases hit with hit | ⟨_,hv,z,hz,hy⟩
  · have he : Close R x y := step_fst hit
    have hn := f.stepS m x y xs he
    by_cases bad : v ∈ r.bad
    · exact Or.inr ⟨f.N1S_N2S m hn,bad⟩
    refine Or.inl ⟨?_,bad⟩
    cases k with
    | false => exact hn
    | true =>
      cases h with
      | false =>
        have e : x = y := step_changed hit (by simp)
        exact e ▸ xs
      | true => exact f.N1B_S m (f.stepB m x y ((r.mem_stageI ..).mp st) he)
  · exact Or.inr ⟨f.stepN m z.1 y (f.stepS m x z.1 xs (step_fst hz)) (step_fst hy),
      (f.special v).mpr hv⟩

theorem Feasible.absorbII (f : r.Feasible R) :
    Layout.Absorbs (ProductEdge (ProductEdge R Ne) Ne) r.ready r.F := by
  rintro m ⟨⟨⟨x,h⟩,g⟩,w⟩ ⟨⟨⟨y,k⟩,d⟩,v⟩ ⟨hx,hg,hw⟩ hit
  change x ∈ r.B m at hx
  change g = false at hg
  subst g
  rw [r.mem_F]
  rcases hit with e | ⟨e,_⟩
  · cases d with
    | false => exact f.stepB m x y hx (step_fst (step_fst e))
    | true =>
      have eq : (x,h) = (y,k) := step_changed e (by simp)
      exact (show x = y from congrArg Prod.fst eq) ▸ hx
  · exact (hw ((f.special w).mpr e)).elim

theorem Feasible.tube_inside (f : r.Feasible R) (m : M) : r.tube m ⊆ r.shaken m := by
  intro x h
  exact f.absorbI m x x h (.inl (.inl rfl))

theorem Feasible.invI (f : r.Feasible R) (i m : M) :
    Invariant (r.stageI i) (r.tube m) ∧ Invariant (r.stageI i) (r.shaken m) := by
  constructor
  · intro x hx y hy h
    by_cases e : i = m
    · subst m; exact hy
    · exact (Set.disjoint_left.mp (r.stageI_disjoint f.toValid i m e) hx h).elim
  · intro x hx y hy h
    by_cases e : i = m
    · subst m; exact f.tube_inside i hy
    · have x1 := f.N1S_N2S i (f.S_N1S i (r.stageI_data f.toValid hx))
      have x2 := r.U_data f.toValid (z := clear x) (i := m) h
      exact (Set.disjoint_left.mp (f.separate i m e) x1 x2).elim

theorem Feasible.insideII (f : r.Feasible R) (m : M) : r.ready m ⊆ r.F m := by
  intro x h
  exact f.absorbII m x x h (.inl (.inl rfl))

theorem Feasible.invII (f : r.Feasible R) (m : M) :
    Invariant r.unprotected (r.ready m) ∧ Invariant r.unprotected (r.F m) :=
  ⟨fun _ hx _ _ h => (r.not_mem_unprotected_of_mem_F (f.insideII m h) hx).elim,
   fun _ hx _ _ h => (r.not_mem_unprotected_of_mem_F (i := m) h hx).elim⟩

end RepairOne.Regions

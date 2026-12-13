import OneWidth
import PaperCapacity

namespace RepairOne.Regions

open Repair RepairCircuits Equiv Set

variable {X W M K : Type}

private def ordinary (r : Regions X W M) (i : M) : Set (StateII X W) :=
  ((r.N1S i ×ˢ {false} ∪ r.S i ×ˢ {true}) ×ˢ {false}) ×ˢ r.badᶜ

private def exceptional (r : Regions X W M) (i : M) : Set (StateII X W) :=
  ((r.N2S i ×ˢ {false} ∪ r.N1S i ×ˢ {true}) ×ˢ {false}) ×ˢ r.bad

private def guardHit (r : Regions X W M) (i : M) : Set (StateII X W) :=
  ((r.B i ×ˢ univ) ×ˢ {true}) ×ˢ univ

private def tightU (r : Regions X W M) (i : M) : Set (StateII X W) :=
  (ordinary r i ∪ exceptional r i) ∪ guardHit r i

private theorem tightU_false (r : Regions X W M) (i : M) (x : X) (h : Bool) (w : W) :
    (((x, h), false), w) ∈ tightU r i ↔
      (x ∈ (if h then r.S i else r.N1S i) ∧ w ∉ r.bad) ∨
      (x ∈ (if h then r.N1S i else r.N2S i) ∧ w ∈ r.bad) := by
  cases h <;> simp [tightU, ordinary, exceptional, guardHit]

private theorem tightU_true (r : Regions X W M) (i : M) (x : X) (h : Bool) (w : W) :
    (((x, h), true), w) ∈ tightU r i ↔ x ∈ r.B i := by
  simp [tightU, ordinary, exceptional, guardHit]

private theorem tightU_subset {r : Regions X W M} (v : r.Valid) (i : M) :
    tightU r i ⊆ r.U i := by
  rintro ⟨⟨⟨x,h⟩,g⟩,w⟩ hz
  cases g with
  | true => exact (r.mem_U_true ..).mpr ((tightU_true ..).mp hz)
  | false =>
    apply (r.mem_U_false ..).mpr
    rcases (tightU_false ..).mp hz with ho | ⟨hx, hw⟩
    · exact Or.inl ho
    · exact Or.inr ⟨by cases h; exact hx; exact v.N1S_N2S i hx, hw⟩

private theorem F_subset_tightU {r : Regions X W M} (v : r.Valid) (i : M) :
    r.F i ⊆ tightU r i := by
  rintro ⟨⟨⟨x,h⟩,g⟩,w⟩ hz
  rw [r.mem_F] at hz
  cases g with
  | true => exact (tightU_true ..).mpr hz
  | false =>
    have hs := v.N1B_S i hz
    have hn := v.S_N1S i hs
    apply (tightU_false ..).mpr
    by_cases hw : w ∈ r.bad
    · exact Or.inr ⟨by cases h; exact v.N1S_N2S i hn; exact hn, hw⟩
    · exact Or.inl ⟨by cases h; exact hn; exact hs, hw⟩

private theorem ncard_prod (s : Set X) (t : Set W) :
    (s ×ˢ t).ncard = s.ncard * t.ncard := by
  simpa only [Nat.card_prod, Set.Nat.card_coe_set_eq] using Nat.card_congr (Equiv.Set.prod s t)

private theorem tightU_card [Finite X] [Finite W] (r : Regions X W M) (i : M) :
    (tightU r i).ncard =
      ((r.N1S i).ncard + (r.S i).ncard) * (r.badᶜ).ncard +
        ((r.N2S i).ncard + (r.N1S i).ncard) * r.bad.ncard +
        2 * (r.B i).ncard * Nat.card W := by
  have h01 : Disjoint ({false} : Set Bool) {true} := disjoint_singleton.mpr Bool.false_ne_true
  have htag : Disjoint (ordinary r i) (exceptional r i) :=
    disjoint_prod.mpr (Or.inr disjoint_compl_left)
  have hg : Disjoint (ordinary r i ∪ exceptional r i) (guardHit r i) :=
    disjoint_union_left.mpr ⟨disjoint_prod.mpr (.inl (disjoint_prod.mpr (.inr h01))),
      disjoint_prod.mpr (.inl (disjoint_prod.mpr (.inr h01)))⟩
  have hh (A B : Set X) : Disjoint (A ×ˢ {false}) (B ×ˢ {true}) :=
    disjoint_prod.mpr (.inr h01)
  rw [tightU, ncard_union_eq hg, ncard_union_eq htag]
  simp only [ordinary, exceptional, guardHit, ncard_prod,
    ncard_union_eq (hh (r.N1S i) (r.S i)), ncard_union_eq (hh (r.N2S i) (r.N1S i)),
    ncard_singleton, Nat.mul_one, ncard_univ]
  rw [show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
  ac_rfl

variable {r : Regions X (Tags K) M} {R : X → X → Prop}

/-- The finite construction with the paper's smaller exceptional slice. -/
structure TightFeasible (r : Regions X (Tags K) M) (R : X → X → Prop) : Prop
    extends r.Valid where
  special : ∀ w, w ∈ r.bad ↔ rare w
  nonempty : ∀ m, (r.S m).Nonempty
  outer : ∀ m, connected R (r.S m)
  escape : connected R r.outsideB
  stepB : ∀ m x y, x ∈ r.B m → Close R x y → y ∈ r.N1B m
  stepS : ∀ m x y, x ∈ r.S m → Close R x y → y ∈ r.N1S m
  stepN : ∀ m x y, x ∈ r.N1S m → Close R x y → y ∈ r.N2S m
  roomI : ∀ m, (r.S m).ncard * Nat.card (Tags K) ≤ (r.B m).ncard * 2 * (r.badᶜ).ncard
  roomII : ∀ m, ((r.N1S m).ncard + (r.S m).ncard) * (r.badᶜ).ncard +
      ((r.N2S m).ncard + (r.N1S m).ncard) * r.bad.ncard +
      2 * (r.B m).ncard * Nat.card (Tags K) ≤ 4 * (r.S m).ncard * Nat.card (Tags K)

private def tightShaken (r : Regions X (Tags K) M) (m : M) : Set (StateI X (Tags K)) :=
  {z | clear z ∈ tightU r m}

private theorem tight_absorbI (f : TightFeasible r R) :
    Layout.Absorbs (ProductEdge R Ne) r.tube (tightShaken r) := by
  rintro m ⟨⟨x,h⟩,w⟩ ⟨⟨y,k⟩,v⟩ hx hit
  have st : (x,h) ∈ r.stageI m := hx
  have xs : x ∈ r.S m := r.stageI_data f.toValid st
  change (((y,k),false),v) ∈ tightU r m
  rw [tightU_false]
  rcases hit with hit | ⟨_,hv,z,hz,hy⟩
  · have hr : Close R x y := step_fst hit
    have hn := f.stepS m x y xs hr
    by_cases bad : v ∈ r.bad
    · exact Or.inr ⟨by cases k; exact f.N1S_N2S m hn; exact hn, bad⟩
    refine Or.inl ⟨?_,bad⟩
    cases k with
    | false => exact hn
    | true =>
      cases h with
      | false =>
        have eq : x = y := step_changed hit (by simp)
        exact eq ▸ xs
      | true => exact f.N1B_S m (f.stepB m x y ((r.mem_stageI ..).mp st) hr)
  · refine Or.inr ⟨?_, (f.special v).mpr hv⟩
    cases k with
    | false => exact f.stepN m z.1 y (f.stepS m x z.1 xs (step_fst hz)) (step_fst hy)
    | true =>
      cases h with
      | true =>
        have hb := (r.mem_stageI ..).mp st
        exact f.stepS m z.1 y (f.N1B_S m (f.stepB m x z.1 hb (step_fst hz))) (step_fst hy)
      | false =>
        by_cases hg : z.2 = true
        · have eq : x = z.1 := step_changed hz (by simp [hg])
          exact f.stepS m z.1 y (eq ▸ xs) (step_fst hy)
        · have eq : z.1 = y := step_changed hy (by simpa using hg)
          exact eq ▸ f.stepS m x z.1 xs (step_fst hz)

private theorem tight_absorbII (f : TightFeasible r R) :
    Layout.Absorbs (ProductEdge (ProductEdge R Ne) Ne) r.ready r.F := by
  rintro m ⟨⟨⟨x,h⟩,g⟩,w⟩ ⟨⟨⟨y,k⟩,d⟩,v⟩ ⟨hx,hg,hw⟩ hit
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

private theorem tight_invI (f : TightFeasible r R) (i m : M) :
    Invariant (r.stageI i) (r.tube m) ∧ Invariant (r.stageI i) (tightShaken r m) := by
  have hd (hm : i ≠ m) : Disjoint (r.stageI i) (r.stageI m) := r.stageI_disjoint f.toValid i m hm
  constructor
  · intro x hx y hy h
    by_cases eq : i = m
    · subst m
      exact hy
    · exact (Set.disjoint_left.mp (hd eq) hx h).elim
  · intro x hx y hy h
    by_cases eq : i = m
    · subst m
      exact tight_absorbI f i y y hy (.inl (.inl rfl))
    · have hxi := f.N1S_N2S i (f.S_N1S i (r.stageI_data f.toValid hx))
      have hxm := r.U_data f.toValid (tightU_subset f.toValid m h)
      exact (Set.disjoint_left.mp (f.separate i m eq) hxi hxm).elim

private theorem tight_packII [Finite X] [Finite K] (f : TightFeasible r R) :
    ∃ p : Equiv.Perm (StateII X (Tags K)), (∀ z, z.1 ∉ r.unprotected → p z = z) ∧
      ∀ i, Set.MapsTo p (tightU r i) (r.V i) := by
  classical
  letI := Fintype.ofFinite K
  have hU (i j : M) (hne : i ≠ j) : Disjoint (tightU r i) (tightU r j) :=
    Disjoint.mono (tightU_subset f.toValid i) (tightU_subset f.toValid j)
      (r.U_disjoint f.toValid i j hne)
  have hV := r.V_disjoint f.toValid
  have avoid {P : M → Set (StateII X (Tags K))}
      (hF : ∀ i, r.F i ⊆ P i) (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (i : M) :
      P i \ r.F i ⊆ r.unprotected.prod univ := by
    intro z hz
    refine ⟨?_, mem_univ _⟩
    intro hzall
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzall
    have hjF : z ∈ r.F j := ⟨hj, mem_univ _⟩
    by_cases hij : i = j
    · subst j
      exact hz.2 hjF
    · exact Set.disjoint_left.mp (hP i j hij) hz.1 (hF j hjF)
  have hcard (i : M) : (tightU r i \ r.F i).ncard ≤ (r.V i \ r.F i).ncard := by
    have h := f.roomII i
    rw [← tightU_card, ← r.ncard_V] at h
    exact Nat.le_of_add_le_add_right (by
      rwa [ncard_diff_add_ncard_of_subset (F_subset_tightU f.toValid i),
        ncard_diff_add_ncard_of_subset (r.F_subset_V f.toValid i)])
  obtain ⟨p, hfix, hmap⟩ := exists_perm_mapsTo (r.unprotected.prod univ)
    (fun i => tightU r i \ r.F i) (fun i => r.V i \ r.F i)
    (avoid (F_subset_tightU f.toValid) hU) (avoid (r.F_subset_V f.toValid) hV)
    (fun i j h => Disjoint.mono diff_subset diff_subset (hU i j h))
    (fun i j h => Disjoint.mono diff_subset diff_subset (hV i j h)) hcard
  have hp : ∀ z, z.1 ∉ r.unprotected → p z = z := fun _ hz => hfix _ (fun h => hz h.1)
  refine ⟨p, hp, ?_⟩
  intro i z hz
  by_cases hF : z ∈ r.F i
  · rw [hp z (r.not_mem_unprotected_of_mem_F hF)]
    exact r.F_subset_V f.toValid i hF
  · exact (hmap i ⟨hz, hF⟩).1

variable {A ι : Type} [Finite ι] [Finite K] [Nonempty K] [Finite M] [Finite A]
  [Finite X] [DecidableEq ι] [DecidableEq A] [DecidableEq K]

private theorem tight_first (f : TightFeasible r R) (L : Layout ι A K) (e : Bits A ≃ AddressI X)
    (he : Layout.Respects (ProductEdge R Ne) e) :
    ∃ p π, L.Safe e r.tube (tightShaken r) π p ∧
      ∀ i, Set.MapsTo π (r.cleanI i) (r.packedI i) := by
  classical
  letI := Fintype.ofFinite M
  letI := Fintype.ofFinite K
  have one (i : M) : ∃ p π, L.Safe e r.tube (tightShaken r) π p ∧
      Fixes (r.stageI i) π ∧ Set.MapsTo π (r.cleanI i) (r.packedI i) := by
    obtain ⟨π,hπ,hc⟩ := r.pack_stageI f.toValid i (f.roomI i)
    obtain ⟨p,hp⟩ := L.compilePerm e he (r.stageI_connected f.toValid R i (f.outer i))
      (fun m => (tight_invI f i m).1) (fun m => (tight_invI f i m).2) (tight_absorbI f) (π := π) hπ
    exact ⟨p,π,hp,hπ,hc⟩
  have aux (s : Finset M) :
      ∃ p π, L.Safe e r.tube (tightShaken r) π p ∧
        (∀ i, Set.MapsTo π (r.tube i) (r.tube i)) ∧
        (∀ i ∈ s, Set.MapsTo π (r.cleanI i) (r.packedI i)) ∧
        ∀ i ∉ s, ∀ z ∈ r.tube i, π z = z := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨[],1,Layout.fromOp he (tight_absorbI f) L.noGates (fun _ => rfl),
        fun _ _ hz => hz,by simp,fun _ _ _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨p,π,a,g,h,k⟩ := ih
      obtain ⟨q,σ,b,j,u⟩ := one i
      have untouched (m) (hne : i ≠ m) (z) (hz : z ∈ r.tube m) : σ z = z :=
        j z (fun e => Set.disjoint_left.mp (r.stageI_disjoint f.toValid i m hne) e hz)
      refine ⟨p ++ q,σ * π,a.append b g (fun m => j.maps (tight_invI f i m).2),
        fun m => (j.maps (tight_invI f i m).1).comp (g m),?_,?_⟩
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
private theorem tight_second (f : TightFeasible r R) (L : Layout ι A K) (e : Bits A ≃ AddressII X)
    (he : Layout.Respects (ProductEdge (ProductEdge R Ne) Ne) e) :
    ∃ p π, L.Safe e r.ready r.F π p ∧ ∀ i, Set.MapsTo π (tightU r i) (r.V i) := by
  letI := Fintype.ofFinite K
  obtain ⟨π,hπ,hu⟩ := tight_packII f
  have inside (i : M) : r.ready i ⊆ r.F i := fun _ h =>
    tight_absorbII f i _ _ h (.inl (.inl rfl))
  obtain ⟨p,hp⟩ := L.compilePerm e he (r.unprotected_connected f.toValid R f.escape)
    (fun m _ hx _ _ h => (r.not_mem_unprotected_of_mem_F (inside m h) hx).elim)
    (fun _ _ hx _ _ h => (r.not_mem_unprotected_of_mem_F h hx).elim)
    (tight_absorbII f) (π := π) hπ
  exact ⟨p,π,hp,hu⟩

omit [Finite ι] [DecidableEq ι] in
private theorem tight_circuit (f : TightFeasible r R) (e : Bits A ≃ X)
    (he : Layout.Respects R e) : ∃ p, ReadableFixed (Retained A K) Bool M 1 p := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite K
  let l := firstWires (A := A) (K := K)
  let d := secondWires (A := A) (K := K)
  obtain ⟨p,π,a,pack⟩ := tight_first f l (extra e) (extra_step he)
  obtain ⟨q,σ,b,place⟩ := tight_second f d (extra (extra e)) (extra_step (extra_step he))
  let S := fun m => {x : Bits (Retained A K) | extract e x ∈ r.S m}
  refine ⟨p ++ q,readableFixed_of_supports S ?_ ?_ ?_⟩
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
  have startC : l.view (extra e) s ∈ r.cleanI m := (r.mem_cleanI ..).mpr ⟨hx,rfl⟩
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
  have finish (u : Bits (Register A K)) (hu : d.view (extra (extra e)) u ∈ tightU r m) :
      retain (run q u) ∈ S m := by
    apply final; rw [b.ideal]; exact place m hu
  cases hits with
  | nil =>
    rw [tr.clean_eq,run_append]
    exact finish _ (F_subset_tightU f.toValid _
      (tight_absorbII f m _ _ ready (.inl (.inl rfl))))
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
          exact F_subset_tightU f.toValid _ ((r.mem_F ..).mpr (f.B_N1B m hB))
        | true => exact (tightU_true ..).mpr hB
      · have hg : z guardWire = false :=
          (hit.passive hq.2.1 (by simp [Ne.symm hi]) s rfl).trans guardZero
        rw [hg]
        exact a.disturbed hit m cleanTube
    · exact final _ (r.F_subset_V f.toValid m (b.disturbed hit m ready))

end RepairOne.Regions

namespace Repair

open RepairCircuits RepairPacking RepairOne

private theorem near_of_close {m : ℕ} {x y : RepairPacking.Word m}
    (h : Close CubeEdge x y) : dist y x ≤ 1 := by
  rcases h with rfl | h
  · simp
  · rw [dist_comm, dist_eq_one.mpr h]

/-- Theorem 9.1. The placement inequalities are multiplied by `2^k`,
with `ε = 2 / 2^k`. The neighbourhoods are on the data cube. -/
theorem paper_finite_one_hit {m k N : ℕ} (hk : 2 ≤ k)
    (S B : Fin N → Finset (RepairPacking.Word m))
    (nonempty : ∀ i, (B i).Nonempty)
    (outer : ∀ i, Regions.connected CubeEdge (S i : Set (RepairPacking.Word m)))
    (inner : ∀ i, neighbourhood (B i) 1 ⊆ S i)
    (apart : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 5 ≤ dist x y)
    (outside : ((⋃ i, (B i : Set (RepairPacking.Word m)))ᶜ : Set (RepairPacking.Word m)).Nonempty ∧
      Regions.connected CubeEdge ((⋃ i, (B i : Set (RepairPacking.Word m)))ᶜ))
    (roomI : ∀ i, (S i).card * 2^k ≤ 2 * (2^k-2) * (B i).card)
    (roomII : ∀ i, (neighbourhood (S i) 1).card * 2^k + (2^k-2) * (S i).card +
      2 * (neighbourhood (S i) 2).card + 2 * (B i).card * 2^k ≤ 4 * (S i).card * 2^k) :
    FixedReaderStore (m+k+3) 2 1 N := by
  classical
  let K := Fin (k-1)
  let r : Regions (RepairPacking.Word m) (Tags K) (Fin N) :=
    ⟨fun i => S i, fun i => B i, fun i => neighbourhood (S i) 1,
      fun i => neighbourhood (S i) 2, fun i => neighbourhood (B i) 1, {w | rare w}⟩
  have htag : Nat.card (Tags K) = 2^k := by
    simp [K, Tags, Nat.card_eq_fintype_card, Fintype.card_pi_const,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hbad : r.bad.ncard = 2 := by
    have h : r.bad = {vacant, marked} := by ext w; simp [r, rare, PairAt]
    rw [h, Set.ncard_pair exceptionEdge.ne]
  have hgood : r.badᶜ.ncard = 2^k-2 := by
    have h := Set.ncard_add_ncard_compl r.bad
    rw [htag, hbad] at h
    omega
  have expand (i : Fin N) (a b : ℕ) (hab : a ≤ b) :
      neighbourhood (S i) a ⊆ neighbourhood (S i) b := by
    intro z hz
    obtain ⟨w, hw, hd⟩ := mem_neighbourhood.mp hz
    exact mem_neighbourhood.mpr ⟨w, hw, hd.trans hab⟩
  have valid : r.Valid := by
    constructor
    · exact fun i _ hx => subset_neighbourhood hx
    · exact fun i _ hx => inner i hx
    · exact fun i _ hx => subset_neighbourhood hx
    · exact fun i _ hx => expand i 1 2 (by decide) hx
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      obtain ⟨x, hx, hzx⟩ := mem_neighbourhood.mp hi
      obtain ⟨y, hy, hzy⟩ := mem_neighbourhood.mp hj
      have hxy := apart i j hij x hx y hy
      have h := dist_triangle x z y
      rw [dist_comm x z] at h
      omega
  have f : r.TightFeasible CubeEdge := by
    refine ⟨valid, fun _ => Iff.rfl, ?_, outer, outside.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨x,hx⟩ := nonempty i
      exact ⟨x, inner i (subset_neighbourhood hx)⟩
    · exact fun i x y hx h => mem_neighbourhood.mpr ⟨x, hx, near_of_close h⟩
    · exact fun i x y hx h => mem_neighbourhood.mpr ⟨x, hx, near_of_close h⟩
    · intro i x y hx h
      obtain ⟨z, hz, hxz⟩ := mem_neighbourhood.mp hx
      exact mem_neighbourhood.mpr ⟨z, hz, (dist_triangle y x z).trans
        (Nat.add_le_add (near_of_close h) hxz)⟩
    · intro i
      rw [htag, hgood]
      change ((S i : Set (RepairPacking.Word m)).ncard * _) ≤
        ((B i : Set (RepairPacking.Word m)).ncard * _ * _)
      simp only [Set.ncard_coe_Finset]
      simpa only [Nat.mul_right_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using roomI i
    · intro i
      rw [htag, hgood, hbad]
      simp only [r, Set.ncard_coe_Finset]
      have hw : 2 ≤ 2^k := le_trans (by decide : 2 ≤ (2 : ℕ)^2)
        (Nat.pow_le_pow_right (by decide) hk)
      have eq : 2^k - 2 + 2 = (2 : ℕ)^k := Nat.sub_add_cancel hw
      have heq : (neighbourhood (S i) 1).card * 2^k =
          (neighbourhood (S i) 1).card * (2^k-2) + (neighbourhood (S i) 1).card * 2 := by
        rw [← Nat.mul_add, eq]
      have h := roomII i
      rw [heq] at h
      simp only [Nat.add_mul, Nat.mul_comm 2, Nat.mul_comm (2^k-2)] at h ⊢
      omega
  letI : Nonempty K := ⟨⟨0, show 0 < k-1 by omega⟩⟩
  obtain ⟨p,hp⟩ := RepairOne.Regions.tight_circuit f (Equiv.refl _) (fun _ _ => Iff.rfl)
  refine ⟨Retained (Fin m) K, Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_, p, hp⟩
  · simp [Nat.card_eq_fintype_card, Retained, K]
    omega
  · simp [Nat.card_eq_fintype_card]

end Repair

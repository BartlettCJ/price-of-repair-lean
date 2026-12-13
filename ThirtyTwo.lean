import OneWidth
import MultiRouteCube

namespace Repair.Witness

open RepairCircuits RepairOne RepairPacking RepairMulti Relation

private def centre (i : Fin 2) : RepairPacking.Word 23 := fun _ => decide (i = 1)

private def exampleRegions : Regions (RepairPacking.Word 23) (Tags (Fin 5)) (Fin 2) where
  B i := {x | RepairPacking.dist x (centre i) ≤ 8}
  S i := {x | RepairPacking.dist x (centre i) ≤ 9}
  N1B i := {x | RepairPacking.dist x (centre i) ≤ 9}
  N1S i := {x | RepairPacking.dist x (centre i) ≤ 10}
  N2S i := {x | RepairPacking.dist x (centre i) ≤ 11}
  bad := {w | rare w}

private theorem apart {i j : Fin 2} (hne : i ≠ j) : RepairPacking.dist (centre i) (centre j) = 23 := by
  have ne : decide (i = 1) ≠ decide (j = 1) := by
    simp only [ne_eq,decide_eq_decide]; omega
  simp [RepairPacking.dist,centre,ne]

private theorem valid : exampleRegions.Valid := by
  constructor
  · intro i x hx
    exact (show RepairPacking.dist x (centre i) ≤ _ from hx).trans (by decide : 8 ≤ 9)
  · exact fun _ _ h => h
  · intro i x hx
    exact (show RepairPacking.dist x (centre i) ≤ _ from hx).trans (by decide : 9 ≤ 10)
  · intro i x hx
    exact (show RepairPacking.dist x (centre i) ≤ _ from hx).trans (by decide : 10 ≤ 11)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have t := dist_triangle (centre i) x (centre j)
    rw [apart hij,dist_comm (centre i)] at t
    have h1 : RepairPacking.dist x (centre i) ≤ 11 := hx
    have h2 : RepairPacking.dist x (centre j) ≤ 11 := hy
    omega

private theorem dist_sum (x : RepairPacking.Word 23) :
    weight x + RepairPacking.dist x (centre 1) = 23 := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (p := fun i : Fin 23 => x i ≠ false)
  simpa [weight,RepairPacking.dist,centre,RepairPacking.zero] using h

private theorem outside (x : RepairPacking.Word 23) :
    x ∈ exampleRegions.outsideB ↔ 9 ≤ weight x ∧ weight x ≤ 14 := by
  have h0 : RepairPacking.dist x (centre 0) = weight x := rfl
  have h1 := dist_sum x
  change (¬ x ∈ ⋃ i, exampleRegions.B i) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · intro h
    have u : ¬RepairPacking.dist x (centre 0) ≤ 8 := fun z => h ⟨0,z⟩
    have v : ¬RepairPacking.dist x (centre 1) ≤ 8 := fun z => h ⟨1,z⟩
    omega
  · rintro h ⟨i,hi⟩
    have hx : RepairPacking.dist x (centre i) ≤ 8 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> omega

private theorem escape : Regions.connected CubeEdge exampleRegions.outsideB := by
  obtain ⟨a,ha⟩ := weight_word_exists (n := 23) 9 (by decide)
  have down (n : ℕ) (x : RepairPacking.Word 23) (eq : weight x = n)
      (h : 9 ≤ n) (k : n ≤ 14) : CubeWithin exampleRegions.outsideB a x := by
    induction n,h using Nat.le_induction generalizing x with
    | base =>
      apply ReflTransGen.mono _ (band_connected 9 (a := a) (b := x) (by omega) (by omega))
      rintro u v ⟨⟨hu,ku⟩,⟨hv,kv⟩,e⟩
      exact ⟨(outside _).mpr ⟨hu,by omega⟩,(outside _).mpr ⟨hv,by omega⟩,e⟩
    | succ n hn ih =>
      obtain ⟨y,hy⟩ := weight_word_exists (n := 23) n (by omega)
      apply (ih y hy (by omega)).trans
      apply ReflTransGen.mono _ (band_connected n (a := y) (b := x) (by omega) (by omega))
      rintro u v ⟨⟨hu,ku⟩,⟨hv,kv⟩,e⟩
      exact ⟨(outside _).mpr ⟨by omega,by omega⟩,(outside _).mpr ⟨by omega,by omega⟩,e⟩
  intro x hx y hy
  obtain ⟨h,k⟩ := (outside x).mp hx
  obtain ⟨u,v⟩ := (outside y).mp hy
  exact (CubeWithin.symm (down _ x rfl h k)).trans (down _ y rfl u v)

private theorem connAux {m : ℕ} (c : RepairPacking.Word m) :
    Regions.connected CubeEdge {x | RepairPacking.dist x c ≤ 9} := by
  let f : Fin 1 → RepairPacking.Word m := fun _ => c
  have eq : {x | RepairPacking.dist x c ≤ 9} = (trimmed f 0 9 0 : Set (RepairPacking.Word m)) := by
    ext x
    simp [f, Fin.forall_fin_one]
  rw [eq]
  intro x hx y hy
  exact ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,dist_eq_one.mp h.2.2⟩)
    (trimmed_path (centres := f) (i := 0) (radius := 9) (margin := 0) hx hy)

private theorem conn (i : Fin 2) : Regions.connected CubeEdge (exampleRegions.S i) :=
  connAux (centre i)

private theorem neighbour {a : RepairPacking.Word 23} {k : ℕ} {x y : RepairPacking.Word 23}
    (hx : RepairPacking.dist x a ≤ k) (h : Close CubeEdge x y) : RepairPacking.dist y a ≤ k+1 := by
  have e : RepairPacking.dist y x ≤ 1 := by
    rcases h with rfl|h
    · simp
    · rw [dist_comm,dist_eq_one.mpr h]
  have t := dist_triangle y x a
  have := hx
  omega

private def sumVol (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumVol n k + n.factorial / (k.factorial * (n-k).factorial)

private theorem vol (k : ℕ) (hk : k ≤ 23) :
    (volume 23 k) = sumVol 23 (k+1) := by
  rw [volume_eq_sum_choose]
  induction k with
  | zero => simp [sumVol]; decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.choose_eq_factorial_div_factorial hk]
    rfl

private theorem size (i : Fin 2) (k : ℕ) (hk : k ≤ 23) :
    ({x | RepairPacking.dist x (centre i) ≤ k} : Set (RepairPacking.Word 23)).ncard = sumVol 23 (k+1) := by
  have eq {n k : ℕ} (a : RepairPacking.Word n) :
      {x | RepairPacking.dist x a ≤ k} = (ball a k : Set (RepairPacking.Word n)) := by
    ext x; simp
  rw [eq,Set.ncard_coe_Finset,card_ball,vol k hk]

private theorem feasible : exampleRegions.Feasible CubeEdge := by
  have bad : exampleRegions.bad.ncard = 2 := by
    have eq : exampleRegions.bad = {vacant,marked} := by
      ext w
      simp [exampleRegions, rare,PairAt]
    rw [eq,Set.ncard_pair exceptionEdge.ne]
  have tags : Nat.card (Tags (Fin 5)) = 64 := by
    simp [Tags, Bits,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
  have good : (exampleRegions.badᶜ).ncard = 62 := by
    have h := Set.ncard_add_ncard_compl exampleRegions.bad
    omega
  refine ⟨valid,fun _ => Iff.rfl,fun i => ⟨centre i,(show RepairPacking.dist (centre i) (centre i) ≤ 9 by simp)⟩,conn,escape,
    fun i _ _ => neighbour (a := centre i) (k := 8),fun i _ _ => neighbour (a := centre i) (k := 9),fun i _ _ => neighbour (a := centre i) (k := 10),?_,?_⟩
  · intro i
    rw [tags,good]
    simp only [exampleRegions,size i 9 (by decide),size i 8 (by decide)]
    decide
  · intro i
    rw [tags,good,bad]
    simp only [exampleRegions,size i 9 (by decide),size i 8 (by decide),
      size i 10 (by decide),size i 11 (by decide)]
    decide

theorem thirty_two : FixedStore 32 2 1 2 := by
  have e : Layout.Respects CubeEdge (Equiv.refl (Bits (Fin 23))) := fun _ _ => Iff.rfl
  simpa using store_of_feasible (by decide : 1 ≤ 5) _ e feasible

#print axioms thirty_two
end Repair.Witness

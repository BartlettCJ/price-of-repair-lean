import SweepBase
import SweepGrowthTags
import PackingLayers

/-! Simultaneously trimmed cells and the three families of address regions. -/

namespace Sweep

open RepairPacking RepairMulti RepairCircuits Finset Relation
open scoped BigOperators

def core {m N : ℕ} (centres : Fin N → Word m) (i : Fin N) (s r j : ℕ) : Finset (Word m) :=
  trimmed centres i (s - (r - j)) (6 * r + 2 * (r - j))

private def outer {m N : ℕ} (centres : Fin N → Word m) (i : Fin N) (s r j : ℕ) : Finset (Word m) :=
  neighbourhood (core centres i s r r) (r + 2 * j)

def fromCentres {m N : ℕ} (b : ℕ) (centres : Fin N → Word m) (i : Fin N) (s r : ℕ) : Data m b where
  S := core centres i s r r
  I j := {x | ∃ y ∈ core centres i s r r, dist x.1 y + weight x.2 ≤ j}
  F j := (core centres i s r j : Set (Word m)) ×ˢ Set.univ
  G j := (outer centres i s r j : Set (Word m)) ×ˢ Set.univ

theorem fromCentres_valid {m b N s r : ℕ} {centres : Fin N → Word m} {i : Fin N}
    (hs : r ≤ s) (hS : (core centres i s r r).Nonempty) : (fromCentres b centres i s r).Valid r := by
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨x, hx, by simp [weight]⟩
  · exact fun _ hx => hx.1
  · rintro j hj x ⟨z, hz, hd⟩
    exact ⟨mem_neighbourhood.mpr ⟨z, hz, by omega⟩, Set.mem_univ _⟩
  · intro j _ x hx
    have hcore : x.1 ∈ core centres i s r j := hx.1
    refine ⟨subset_neighbourhood ?_, Set.mem_univ _⟩
    exact mem_trimmed_of_dist_le (t := 0) hcore (by simp) (by omega) (by omega)
  · rintro j _ x ⟨z, hz, hxz⟩ y hxy
    refine ⟨z, hz, ?_⟩
    have htri := dist_triangle y.1 x.1 z
    have hflag := weight_le_add_dist x.2 y.2
    rw [addrDist, dist_comm x.1 y.1] at hxy
    omega
  · intro j hj x hx y hxy
    have hcore : x.1 ∈ core centres i s r j := hx.1
    have hd : dist y.1 x.1 ≤ 1 := by
      rw [addrDist, dist_comm x.1 y.1] at hxy
      omega
    exact ⟨mem_trimmed_of_dist_le hcore hd (by omega) (by omega), Set.mem_univ _⟩
  · intro j _ x hx y hxy
    have hout : x.1 ∈ outer centres i s r j := hx.1
    obtain ⟨z, hz, hxz⟩ := mem_neighbourhood.mp hout
    refine ⟨mem_neighbourhood.mpr ⟨z, hz, ?_⟩, Set.mem_univ _⟩
    have htri := dist_triangle y.1 x.1 z
    rw [addrDist, dist_comm x.1 y.1] at hxy
    omega
  · intro j _ x hx y hy
    have hpx : x.1 ∈ outer centres i s r j := hx.1
    have hpy : y.1 ∈ outer centres i s r j := hy.1
    have hp := neighbourhood_trimmed_path hpx hpy
    have hdata : ReflTransGen
        (fun u v : Addr m b => u ∈ (fromCentres b centres i s r).G j ∧
          v ∈ (fromCentres b centres i s r).G j ∧ addrDist u v = 1) x (y.1, x.2) := by
      refine ReflTransGen.lift (fun w => (w, x.2)) ?_ hp
      intro u v huv
      exact ⟨⟨huv.1, Set.mem_univ _⟩, ⟨huv.2.1, Set.mem_univ _⟩,
        by simpa [addrDist] using huv.2.2⟩
    have hflags : ReflTransGen
        (fun u v : Addr m b => u ∈ (fromCentres b centres i s r).G j ∧
          v ∈ (fromCentres b centres i s r).G j ∧ addrDist u v = 1) (y.1, x.2) y := by
      refine ReflTransGen.lift (fun w => (y.1, w)) ?_ (cube_connected x.2 y.2)
      intro u v huv
      exact ⟨⟨hpy, Set.mem_univ _⟩, ⟨hpy, Set.mem_univ _⟩,
        by simpa [addrDist] using (dist_eq_one.mpr huv)⟩
    exact hdata.trans hflags

theorem fromCentres_disjoint {m b N s r : ℕ} {centres : Fin N → Word m} {i i' : Fin N}
    (h : i ≠ i') : Disjoint ((fromCentres b centres i s r).G r) ((fromCentres b centres i' s r).G r) := by
  have hd : Disjoint (outer centres i s r r) (outer centres i' s r r) :=
    disjoint_neighbourhood_trimmed h (by omega)
  exact Set.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp hd hx.1 hy.1

private theorem ncard_product {α β : Type*} (U : Set α) (V : Set β) :
    (U ×ˢ V).ncard = U.ncard * V.ncard := by
  rw [← Set.Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.prod U V), Nat.card_prod,
    Set.Nat.card_coe_set_eq, Set.Nat.card_coe_set_eq]

theorem fromCentres_output_card {m b N s r j : ℕ} {centres : Fin N → Word m} {i : Fin N} :
    ((fromCentres b centres i s r).F j).ncard = 2 ^ b * (core centres i s r j).card := by
  change ((core centres i s r j : Set (Word m)) ×ˢ (Set.univ : Set (Word b))).ncard = _
  rw [ncard_product, word_ncard, Set.ncard_coe_Finset, Nat.mul_comm]

theorem fromCentres_outer_card {m b N s r j : ℕ} {centres : Fin N → Word m} {i : Fin N} :
    ((fromCentres b centres i s r).G j).ncard ≤ 2 ^ b * volume m (s + (r + 2 * j)) := by
  change ((outer centres i s r j : Set (Word m)) ×ˢ (Set.univ : Set (Word b))).ncard ≤ _
  rw [ncard_product, word_ncard, Set.ncard_coe_Finset, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  rw [← card_ball (centres i)]
  exact card_le_card (neighbourhood_subset_ball (by
    simpa [core] using trimmed_subset_ball centres i s (6 * r)))

/-- Each flag weight has its own data radius in the enlarged entry set. -/
def inputBound (m b s j : ℕ) : ℕ :=
  ∑ u ∈ range (j + 1), b.choose u * volume m (s + (j - u))

theorem fromCentres_input_card {m b N s r j : ℕ} {centres : Fin N → Word m} {i : Fin N} :
    ((fromCentres b centres i s r).I j).ncard ≤ inputBound m b s j := by
  classical
  let layer (u : ℕ) := (ball (centres i) (s + (j - u))).product
    (univ.filter fun x : Word b => weight x = u)
  let bound := (range (j + 1)).biUnion layer
  have hbound : (fromCentres b centres i s r).I j ⊆ (bound : Set (Addr m b)) := by
    intro x hx
    obtain ⟨z, hz, hdist⟩ := hx
    have hrad : dist z (centres i) ≤ s := by simpa [core] using (mem_trimmed.mp hz).1
    have htri := dist_triangle x.1 z (centres i)
    exact Finset.mem_biUnion.mpr ⟨weight x.2, mem_range.mpr (by omega),
      mem_product.mpr ⟨mem_ball.mpr (by omega), by simp⟩⟩
  refine (Set.ncard_le_ncard hbound).trans ?_
  rw [Set.ncard_coe_Finset]
  calc
    _ ≤ ∑ u ∈ range (j + 1), (layer u).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro u _
      refine (Finset.card_product _ _).trans ?_
      rw [show (univ.filter fun x : Word b => weight x = u).card = b.choose u from card_layer b u,
        card_ball, Nat.mul_comm]

theorem exists_core_card_bound (m N s r : ℕ) :
    ∃ centres : Fin N → Word m, ∀ i j,
      (volume m (s - (r - j)) - (core centres i s r j).card) * 2 ^ m ≤
        (N - 1) * (volume m (s + 8 * r) * volume m s) := by
  obtain ⟨centres, h⟩ := exists_trimmed_card_bound m N s (8 * r)
  exact ⟨centres, fun i j => h i _ _ (by omega) (by omega)⟩

end Sweep

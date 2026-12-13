import OneSafety
import PackingLayers
import Mathlib.Data.Fintype.Option

/-! A finite family of feasible two-flag repair regions from trimmed Hamming balls. -/

namespace RepairOne

open Repair RepairCircuits RepairPacking Relation Set

abbrev OneFlipData (m l : ℕ) := Word m × Word l
abbrev OneFlipEdge {m l : ℕ} : OneFlipData m l → OneFlipData m l → Prop :=
  ProductEdge CubeEdge CubeEdge

private def topWord (l : ℕ) : Word l := fun _ => true

/-- Take the product with the extra data cube, omitting its all-ones word from the cores. -/
def oneFlipRegions {m N : ℕ} (l k s : ℕ) (centres : Fin N → Word m) :
    Regions (OneFlipData m l) (Tags (Fin k)) (Fin N) where
  S i := (oneFlipRegion centres i s : Set (Word m)) ×ˢ univ
  B i := (oneFlipCore centres i s : Set (Word m)) ×ˢ ({topWord l} : Set (Word l))ᶜ
  N1S i := (neighbourhood (oneFlipRegion centres i s) 1 : Set (Word m)) ×ˢ univ
  N2S i := (neighbourhood (oneFlipRegion centres i s) 2 : Set (Word m)) ×ˢ univ
  N1B i := (neighbourhood (oneFlipCore centres i s) 1 : Set (Word m)) ×ˢ univ
  bad := {w | rare w}

private theorem ncard_product {α β : Type*} (s : Set α) (t : Set β) :
    (s ×ˢ t).ncard = s.ncard * t.ncard := by
  simpa only [Nat.card_prod, Set.Nat.card_coe_set_eq] using Nat.card_congr (Equiv.Set.prod s t)

private theorem ncard_compl {α : Type*} [Finite α] (s : Set α) : sᶜ.ncard = Nat.card α - s.ncard := by
  have h := Set.ncard_add_ncard_compl s
  omega

private theorem card_word (l : ℕ) : Nat.card (Word l) = 2 ^ l := by
  simp [Word, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

private theorem card_tags (k : ℕ) : Nat.card (Tags (Fin k)) = 2 ^ (k + 1) := by
  simp [Tags, Bits, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

private theorem ncard_rare (k : ℕ) : ({w : Tags (Fin k) | rare w} : Set _).ncard = 2 := by
  have h : ({w : Tags (Fin k) | rare w} : Set _) = {vacant, marked} := by
    ext w
    simp [rare, PairAt]
  rw [h, Set.ncard_pair exceptionEdge.ne]

private theorem close_dist {m l : ℕ} {x y : OneFlipData m l}
    (h : Close OneFlipEdge x y) : dist y.1 x.1 ≤ 1 := by
  rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
  · cases h
    simp
  · rw [dist_comm, dist_eq_one.mpr h]
  · simp [h]

private theorem oneFlip_outer_connected {m l N s : ℕ} (centres : Fin N → Word m) (i : Fin N) :
    Regions.connected (OneFlipEdge (m := m) (l := l))
      ((oneFlipRegion centres i s : Set (Word m)) ×ˢ univ) := by
  apply product_connected
  · intro x hx y hy
    apply ReflTransGen.mono (r := fun u v => u ∈ oneFlipRegion centres i s ∧
      v ∈ oneFlipRegion centres i s ∧ dist u v = 1) _ (trimmed_path hx hy)
    exact fun _ _ h => ⟨h.1, h.2.1, dist_eq_one.mp h.2.2⟩
  · intro x _ y _
    exact ReflTransGen.mono (fun _ _ h => ⟨mem_univ _, mem_univ _, h⟩) (cube_connected x y)

private theorem oneFlip_escape {m l k N s : ℕ} (centres : Fin N → Word m) :
    Regions.connected OneFlipEdge (oneFlipRegions l k s centres).outsideB := by
  let D := (oneFlipRegions l k s centres).outsideB
  let Step : OneFlipData m l → OneFlipData m l → Prop :=
    fun a b => a ∈ D ∧ b ∈ D ∧ OneFlipEdge a b
  have topMem (x : Word m) : (x, topWord l) ∈ D := by
    intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.2 (Set.mem_singleton _)
  have fullFibre (x : Word m) (u : Word l) (hu : (x, u) ∈ D) (hne : u ≠ topWord l) :
      ∀ v : Word l, (x, v) ∈ D := by
    intro v hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact hu (Set.mem_iUnion.mpr ⟨i, ⟨hi.1, hne⟩⟩)
  have fibre (x : Word m) (u : Word l) (hu : (x, u) ∈ D) :
      ReflTransGen Step (x, u) (x, topWord l) ∧ ReflTransGen Step (x, topWord l) (x, u) := by
    by_cases h : u = topWord l
    · subst u
      exact ⟨.refl, .refl⟩
    · have hwalk (v w : Word l) : ReflTransGen Step (x, v) (x, w) :=
        ReflTransGen.lift (Prod.mk x)
          (fun a b e => ⟨fullFibre x u hu h a, fullFibre x u hu h b, Or.inr ⟨rfl, e⟩⟩)
          (cube_connected v w)
      exact ⟨hwalk _ _, hwalk _ _⟩
  rintro ⟨x, u⟩ hx ⟨y, v⟩ hy
  have topPath : ReflTransGen Step (x, topWord l) (y, topWord l) :=
    ReflTransGen.lift (fun z => (z, topWord l))
      (fun a b e => ⟨topMem a, topMem b, Or.inl ⟨e, rfl⟩⟩) (cube_connected x y)
  exact (fibre x u hx).1.trans (topPath.trans (fibre y v hy).2)

/-- Lower bounds for the two trimmed volumes and upper bounds for the full balls
give a sufficient integer certificate for the finite one-flip construction. -/
theorem oneFlipRegions_feasible {m l k N s L : ℕ} (centres : Fin N → Word m)
    (hs : 0 < s) (hL : L < volume m (s - 1))
    (hcore : ∀ i, volume m (s - 1) - L ≤ (oneFlipCore centres i s).card)
    (hregion : ∀ i, volume m s - L ≤ (oneFlipRegion centres i s).card)
    (hI : volume m s * 2 ^ l * 2 ^ (k + 1) ≤
      (volume m (s - 1) - L) * (2 ^ l - 1) * 2 * (2 ^ (k + 1) - 2))
    (hII : (volume m (s + 1) + volume m s) * 2 ^ l * (2 ^ (k + 1) - 2) +
      4 * volume m (s + 2) * 2 ^ l + 2 * volume m (s - 1) * (2 ^ l - 1) * 2 ^ (k + 1) ≤
      4 * (volume m s - L) * 2 ^ l * 2 ^ (k + 1)) :
    (oneFlipRegions l k s centres).Feasible OneFlipEdge := by
  let r := oneFlipRegions l k s centres
  have Bcard (i : Fin N) : (r.B i).ncard = (oneFlipCore centres i s).card * (2 ^ l - 1) := by
    simp only [r, oneFlipRegions, ncard_product, Set.ncard_coe_Finset, ncard_compl,
      card_word, Set.ncard_singleton]
  have Scard (i : Fin N) : (r.S i).ncard = (oneFlipRegion centres i s).card * 2 ^ l := by
    simp only [r, oneFlipRegions, ncard_product, Set.ncard_coe_Finset, Set.ncard_univ, card_word]
  have N1card (i : Fin N) :
      (r.N1S i).ncard = (neighbourhood (oneFlipRegion centres i s) 1).card * 2 ^ l := by
    simp only [r, oneFlipRegions, ncard_product, Set.ncard_coe_Finset, Set.ncard_univ, card_word]
  have N2card (i : Fin N) :
      (r.N2S i).ncard = (neighbourhood (oneFlipRegion centres i s) 2).card * 2 ^ l := by
    simp only [r, oneFlipRegions, ncard_product, Set.ncard_coe_Finset, Set.ncard_univ, card_word]
  have badCard : r.bad.ncard = 2 := ncard_rare k
  have goodCard : r.badᶜ.ncard = 2 ^ (k + 1) - 2 := by rw [ncard_compl, card_tags, badCard]
  have Bupper (i : Fin N) : (r.B i).ncard ≤ volume m (s - 1) * (2 ^ l - 1) := by
    rw [Bcard, ← card_ball (centres i)]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (trimmed_subset_ball centres i _ _))
  have Supper (i : Fin N) : (r.S i).ncard ≤ volume m s * 2 ^ l := by
    rw [Scard, ← card_ball (centres i)]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (trimmed_subset_ball centres i _ _))
  have N1upper (i : Fin N) : (r.N1S i).ncard ≤ volume m (s + 1) * 2 ^ l := by
    rw [N1card, ← card_ball (centres i)]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card
      (neighbourhood_subset_ball (trimmed_subset_ball centres i s 4)))
  have N2upper (i : Fin N) : (r.N2S i).ncard ≤ volume m (s + 2) * 2 ^ l := by
    rw [N2card, ← card_ball (centres i)]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card
      (neighbourhood_subset_ball (trimmed_subset_ball centres i s 4)))
  refine {
    toValid := {
      B_N1B := fun _ _ h => ⟨subset_neighbourhood h.1, mem_univ _⟩
      N1B_S := fun _ _ h => ⟨neighbourhood_oneFlipCore_subset hs h.1, mem_univ _⟩
      S_N1S := fun _ _ h => ⟨subset_neighbourhood h.1, mem_univ _⟩
      N1S_N2S := ?_
      separate := ?_ }
    special := fun _ => Iff.rfl
    nonempty := ?_
    outer := oneFlip_outer_connected centres
    escape := oneFlip_escape centres
    stepB := fun _ x _ hx h => ⟨mem_neighbourhood.mpr ⟨x.1, hx.1, close_dist h⟩, mem_univ _⟩
    stepS := fun _ x _ hx h => ⟨mem_neighbourhood.mpr ⟨x.1, hx.1, close_dist h⟩, mem_univ _⟩
    stepN := fun _ x _ hx h => ⟨neighbourhood_neighbourhood_subset
      (mem_neighbourhood.mpr ⟨x.1, hx.1, close_dist h⟩), mem_univ _⟩
    roomI := ?_
    roomII := ?_ }
  · intro i z hz
    obtain ⟨x, hx, hd⟩ := mem_neighbourhood.mp hz.1
    exact ⟨mem_neighbourhood.mpr ⟨x, hx, hd.trans (by decide)⟩, mem_univ _⟩
  · intro i j hij
    have hsep := disjoint_neighbourhood_trimmed (centres := centres) (radius := s)
      (margin := 4) (t := 2) hij (by decide)
    exact Set.disjoint_prod.mpr (Or.inl (Finset.disjoint_coe.mpr hsep))
  · intro i
    have hpos : 0 < (oneFlipRegion centres i s).card := calc
      0 < volume m s - L := Nat.sub_pos_of_lt (hL.trans_le (volume_mono (Nat.sub_le s 1)))
      _ ≤ (oneFlipRegion centres i s).card := hregion i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨(x, topWord l), hx, mem_univ _⟩
  · intro i
    rw [card_tags, goodCard]
    have Blower : (volume m (s - 1) - L) * (2 ^ l - 1) ≤ (r.B i).ncard := by
      rw [Bcard]
      exact Nat.mul_le_mul_right _ (hcore i)
    exact (Nat.mul_le_mul_right _ (Supper i)).trans (hI.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Blower)))
  · intro i
    rw [card_tags, goodCard, badCard]
    have Slower : (volume m s - L) * 2 ^ l ≤ (r.S i).ncard := by
      rw [Scard]
      exact Nat.mul_le_mul_right _ (hregion i)
    calc
      _ ≤ (volume m (s + 1) * 2 ^ l + volume m s * 2 ^ l) * (2 ^ (k + 1) - 2) +
          2 * (volume m (s + 2) * 2 ^ l) * 2 +
          2 * (volume m (s - 1) * (2 ^ l - 1)) * 2 ^ (k + 1) := by
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.add_le_add (N1upper i) (Supper i)))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (N2upper i))))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Bupper i)))
      _ = (volume m (s + 1) + volume m s) * 2 ^ l * (2 ^ (k + 1) - 2) +
          4 * volume m (s + 2) * 2 ^ l + 2 * volume m (s - 1) * (2 ^ l - 1) * 2 ^ (k + 1) := by
        rw [← show 2 * 2 = 4 from rfl]
        simp only [Nat.add_mul]
        ac_rfl
      _ ≤ 4 * (volume m s - L) * 2 ^ l * 2 ^ (k + 1) := hII
      _ ≤ _ := by
        rw [Nat.mul_assoc 4]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Slower)

/-- Integer inequalities on the full balls and the trimming budget suffice for
`N` simultaneously feasible one-flip regions. -/
theorem exists_feasible_oneFlip (m l k N s L : ℕ)
    (hs : 0 < s) (hL : L < volume m (s - 1))
    (htrim : (N - 1) * (volume m (s + 6) * volume m s) ≤ L * 2 ^ m)
    (hI : volume m s * 2 ^ l * 2 ^ (k + 1) ≤
      (volume m (s - 1) - L) * (2 ^ l - 1) * 2 * (2 ^ (k + 1) - 2))
    (hII : (volume m (s + 1) + volume m s) * 2 ^ l * (2 ^ (k + 1) - 2) +
      4 * volume m (s + 2) * 2 ^ l + 2 * volume m (s - 1) * (2 ^ l - 1) * 2 ^ (k + 1) ≤
      4 * (volume m s - L) * 2 ^ l * 2 ^ (k + 1)) :
    ∃ r : Regions (OneFlipData m l) (Tags (Fin k)) (Fin N), r.Feasible OneFlipEdge := by
  obtain ⟨centres, hcentres⟩ := exists_oneFlip_card_bounds m N s
  have cardLower {v c : ℕ} (h : (v - c) * 2 ^ m ≤ L * 2 ^ m) : v - L ≤ c := by
    have hl := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide : 0 < 2))
    omega
  exact ⟨oneFlipRegions l k s centres, oneFlipRegions_feasible centres hs hL
    (fun i => cardLower ((hcentres i).1.trans htrim))
    (fun i => cardLower ((hcentres i).2.trans htrim)) hI hII⟩

end RepairOne

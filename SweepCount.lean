import SweepFree
import SweepGrowthTags
import Mathlib.Order.Interval.Finset.Nat

/-! Count losses and available destinations by their fibres over each
clock group. A sweep loss uses at most one layer in each of its two
regions. A final-transfer loss can use the entire special band. -/
namespace Sweep

open RepairPacking RepairMulti Set Finset
open scoped BigOperators

variable {m b k l q r j lo hi : ℕ}
variable {a : Data m b} {s t : Frame q}

private def window (C : Set (Addr m b)) (Y : Set (Word l)) (Z : Set (Word q))
    (V : Word q → Set (Word k)) : Set (Point m b k l q) :=
  {x | x.1 ∈ C ∧ x.2.2.1 ∈ Y ∧ x.2.2.2 ∈ Z ∧ x.2.1 ∈ V x.2.2.2}

private def windowEquiv (C : Set (Addr m b)) (Y : Set (Word l)) (Z : Set (Word q))
    (V : Word q → Set (Word k)) :
    ↥(window C Y Z V) ≃ C × Y × (Σ z : Z, ↥(V z.1)) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2.2.1, x.2.2.1⟩,
    ⟨⟨x.1.2.2.2, x.2.2.2.1⟩, ⟨x.1.2.1, x.2.2.2.2⟩⟩)
  invFun x := ⟨(x.1.1, x.2.2.2.1, x.2.1.1, x.2.2.1.1),
    x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2⟩
  left_inv := by rintro ⟨⟨c,v,y,z⟩, hc,hy,hz,hv⟩; rfl
  right_inv := by rintro ⟨⟨c,hc⟩, ⟨y,hy⟩, ⟨⟨z,hz⟩, ⟨v,hv⟩⟩⟩; rfl

private theorem window_card (C : Set (Addr m b)) (Y : Set (Word l)) (Z : Set (Word q))
    [Fintype ↥Z] (V : Word q → Set (Word k)) :
    (window C Y Z V).ncard = C.ncard * (Y.ncard * ∑ z : Z, (V z.1).ncard) := by
  classical
  letI (z : Z) : Fintype ↥(V z.1) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_congr (windowEquiv C Y Z V),
    Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem window_le (C : Set (Addr m b)) (Y : Set (Word l)) (Z : Set (Word q))
    (V : Word q → Set (Word k)) {h : ℕ} (hb : ∀ z ∈ Z, (V z).ncard ≤ h) :
    (window C Y Z V).ncard ≤ h * Y.ncard * Z.ncard * C.ncard := by
  classical
  letI : Fintype ↥Z := Fintype.ofFinite _
  have hs : (∑ z : Z, (V z.1).ncard) ≤ Z.ncard * h := calc
    _ ≤ ∑ _z : Z, h := Finset.sum_le_sum fun z _ => hb z.1 z.2
    _ = _ := by simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [window_card]
  calc
    _ ≤ C.ncard * (Y.ncard * (Z.ncard * h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ac_rfl

private theorem window_ge (C : Set (Addr m b)) (Y : Set (Word l)) (Z : Set (Word q))
    (V : Word q → Set (Word k)) {h : ℕ} (hb : ∀ z ∈ Z, h ≤ (V z).ncard) :
    h * Y.ncard * Z.ncard * C.ncard ≤ (window C Y Z V).ncard := by
  classical
  letI : Fintype ↥Z := Fintype.ofFinite _
  have hs : Z.ncard * h ≤ ∑ z : Z, (V z.1).ncard := calc
    _ = ∑ _z : Z, h := by simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ ≤ _ := Finset.sum_le_sum fun z _ => hb z.1 z.2
  rw [window_card]
  calc
    _ = C.ncard * (Y.ncard * (Z.ncard * h)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)

private def layerSet (k w : ℕ) : Set (Word k) := {v | weight v = w}

private theorem band_le {k a b h cap : ℕ}
    (hcap : b + 1 - a ≤ cap) (hc : ∀ w, a ≤ w → w ≤ b → k.choose w ≤ h) :
    ({v : Word k | a ≤ weight v ∧ weight v ≤ b} : Set _).ncard ≤ h * cap := by
  classical
  let L (w : ℕ) := (Set.toFinite (layerSet k w)).toFinset
  have hmem (w : ℕ) (v : Word k) : v ∈ L w ↔ weight v = w := by simp [L, layerSet]
  have he : ({v : Word k | a ≤ weight v ∧ weight v ≤ b} : Set _) =
      ↑((Finset.Icc a b).biUnion L) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, hmem]
    exact ⟨fun hv => ⟨_, hv, rfl⟩, by rintro ⟨_, hw, rfl⟩; exact hw⟩
  have hcard (w : ℕ) : (L w).card = k.choose w := by
    rw [← weight_ncard]
    exact (Set.ncard_eq_toFinset_card (layerSet k w) _).symm
  rw [he, Set.ncard_coe_Finset]
  calc
    _ ≤ ∑ w ∈ Finset.Icc a b, (L w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ Finset.Icc a b, h := Finset.sum_le_sum fun w hw => by
      rw [hcard]; exact hc w (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2
    _ = h * (b + 1 - a) := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcap

private theorem offsets (hj : j ≤ r) :
    A r j ≤ B r r ∧ B r j ≤ B r r ∧ B r r + 1 ≤ T r q := by
  have hp : 0 < (2 : ℕ)^q := by positivity
  have hd : D r ≤ T r q := by
    unfold T
    exact Nat.le_mul_of_pos_left _ hp
  have hD : B r r + 1 ≤ D r := by unfold D E; omega
  refine ⟨?_, ?_, by omega⟩
  · unfold A B; omega
  · unfold B; omega

private theorem dst_ge (d : Shift r s t) (hj : j ≤ r) (sz : Sizes r k l q lo hi)
    (hnear : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q) :
    lo * (2^l - (special l j).ncard) * ({z : Word q | t.p z = s.p z+1} : Set _).ncard *
        (a.F j).ncard ≤ (Dst (k := k) (l := l) a r s t j).ncard := by
  let Y : Set (Word l) := {y | 8*j ≤ weight y}
  let Z : Set (Word q) := {z | t.p z = s.p z+1}
  let V (z : Word q) := layerSet k (s.p z + 1 - A r j)
  have ho := offsets (q := q) hj
  have he : (Dst (k := k) (l := l) a r s t j) = window (a.F j) Y Z V := by
    ext x
    change (x.1 ∈ a.F j ∧ 8*j ≤ weight x.2.2.1 ∧ t.p x.2.2.2 = s.p x.2.2.2+1 ∧
      weight x.2.1 + A r j = s.p x.2.2.2+1) ↔
      (x.1 ∈ a.F j ∧ 8*j ≤ weight x.2.2.1 ∧ t.p x.2.2.2 = s.p x.2.2.2+1 ∧
        weight x.2.1 = s.p x.2.2.2+1-A r j)
    have hlow := d.low x.2.2.2
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨h₁,h₂,h₃,by omega⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨h₁,h₂,h₃,by omega⟩
  have hy : Y.ncard = 2^l - (special l j).ncard := ordinaryCount_eq _ _
  rw [he, ← hy]
  apply window_ge
  intro z _
  change lo ≤ ({v : Word k | weight v = s.p z + 1 - A r j} : Set _).ncard
  rw [weight_ncard]
  have hhigh := d.high z
  obtain ⟨hl, hu⟩ := hnear z
  exact (sz.bounds _ (by omega) (by omega)).1

private theorem lost_live_le (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (sz : Sizes r k l q lo hi) (hlive : t.live)
    (hnear : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q) :
    (Lost (k := k) (l := l) a r s t j).ncard ≤
      hi * (2^l * 2^q * (a.I j).ncard + (special l j).ncard * 2^q * (a.G j).ncard) := by
  let R := window (a.I j) (Set.univ : Set (Word l)) (Set.univ : Set (Word q))
    (fun _ => layerSet k (s.c + A r j))
  let G := window (a.G j) (special l j) (Set.univ : Set (Word q))
    (fun z => layerSet k (s.p z - B r j))
  have ho := offsets (q := q) hj
  have hs : Lost (k := k) (l := l) a r s t j ⊆ R ∪ G := by
    intro x hx
    rcases lost_cases d v hj hx with ⟨_,_,hI,hwI,_⟩ | ⟨hG,hy,_,_,hwG,_⟩
    · exact Or.inl ⟨hI,Set.mem_univ _,Set.mem_univ _,hwI⟩
    · have hw := hwG hlive
      exact Or.inr ⟨hG,hy,Set.mem_univ _,by change weight x.2.1 = _; omega⟩
  have hR : R.ncard ≤ hi * 2^l * 2^q * (a.I j).ncard := by
    rw [← word_ncard l, ← word_ncard q]
    apply window_le
    intro z _
    change ({w : Word k | weight w = s.c + A r j} : Set _).ncard ≤ hi
    rw [weight_ncard]
    obtain ⟨hl, hu⟩ := hnear z
    have hh := d.high z
    exact (sz.bounds _ (by omega) (by omega)).2
  have hG : G.ncard ≤ hi * (special l j).ncard * 2^q * (a.G j).ncard := by
    rw [← word_ncard q]
    apply window_le
    intro z _
    change ({w : Word k | weight w = s.p z - B r j} : Set _).ncard ≤ hi
    rw [weight_ncard]
    obtain ⟨hl, hu⟩ := hnear z
    have hh := d.high z
    exact (sz.bounds _ (by omega) (by omega)).2
  calc
    _ ≤ (R ∪ G).ncard := Set.ncard_le_ncard hs
    _ ≤ R.ncard + G.ncard := Set.ncard_union_le _ _
    _ ≤ _ := by simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.add_le_add hR hG

private theorem lost_stop_le (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (sz : Sizes r k l q lo hi) (hstop : ¬ t.live)
    (hnear : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q)
    (hwidth : ∀ z, s.c ≤ s.p z + D r) :
    (Lost (k := k) (l := l) a r s t j).ncard ≤
      hi * J r * (special l j).ncard * 2^q * (a.G j).ncard := by
  let V (z : Word q) : Set (Word k) :=
    {w | s.p z - B r j ≤ weight w ∧ weight w ≤ s.c + B r j}
  have ho := offsets (q := q) hj
  have hs : Lost (k := k) (l := l) a r s t j ⊆
      window (a.G j) (special l j) (Set.univ : Set (Word q)) V := by
    intro x hx
    rcases lost_cases d v hj hx with ⟨h,_,_⟩ | ⟨hG,hy,hlo,hhi,_,_⟩
    · exact (hstop h).elim
    · exact ⟨hG,hy,Set.mem_univ _,⟨Nat.sub_le_of_le_add hlo,hhi⟩⟩
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [← word_ncard q]
  apply window_le
  intro z _
  have hw := hwidth z
  obtain ⟨hl, hu⟩ := hnear z
  have hc := d.high z
  apply band_le (h := hi) (cap := J r)
  · unfold J; omega
  · intro w hwlo hwhi
    exact (sz.bounds _ (by omega) (by omega)).2

/-- At each moving or closing stage the available destinations suffice
for all losses of the given message. -/
theorem room_fits (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (sz : Sizes r k l q lo hi) (room : a.Room r k l q lo hi)
    (hnear : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q)
    (hwidth : ∀ z, s.c ≤ s.p z + D r)
    (hmany : (t.live → 2^q-1 ≤ ({z : Word q | t.p z = s.p z+1} : Set _).ncard) ∧
      (¬t.live → 2^q ≤ ({z : Word q | t.p z = s.p z+1} : Set _).ncard)) :
    (Lost (k := k) (l := l) a r s t j).ncard ≤ (Dst (k := k) (l := l) a r s t j).ncard := by
  have hd := dst_ge (a := a) d hj sz hnear
  classical
  by_cases hl : t.live
  · refine (lost_live_le d v hj sz hl hnear).trans ((room.move j hj).trans (le_trans ?_ hd))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmany.1 hl))
  · refine (lost_stop_le d v hj sz hl hnear hwidth).trans ((room.close j hj).trans (le_trans ?_ hd))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmany.2 hl))

/-- Lemma 7.1 before division by the largest layer size times the two
auxiliary cube sizes. The two branches distinguish a regular shift from
the final transfer. -/
theorem place_counts (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (sz : Sizes r k l q lo hi)
    (hnear : ∀ z, k/2 ≤ s.p z + 2*T r q ∧ s.c ≤ k/2 + 2*T r q)
    (hwidth : ∀ z, s.c ≤ s.p z + D r)
    (hmany : (t.live → 2^q-1 ≤ ({z : Word q | t.p z = s.p z+1} : Set _).ncard) ∧
      (¬t.live → 2^q ≤ ({z : Word q | t.p z = s.p z+1} : Set _).ncard)) :
    (t.live →
      (Lost (k := k) (l := l) a r s t j).ncard ≤
        hi * (2^l * 2^q * (a.I j).ncard + (special l j).ncard * 2^q * (a.G j).ncard) ∧
      lo * (2^l - (special l j).ncard) * (2^q-1) * (a.F j).ncard ≤
        (Dst (k := k) (l := l) a r s t j).ncard) ∧
    (¬t.live →
      (Lost (k := k) (l := l) a r s t j).ncard ≤
        hi * J r * (special l j).ncard * 2^q * (a.G j).ncard ∧
      lo * (2^l - (special l j).ncard) * 2^q * (a.F j).ncard ≤
        (Dst (k := k) (l := l) a r s t j).ncard) := by
  have hd := dst_ge (a := a) d hj sz hnear
  exact ⟨fun hl => ⟨lost_live_le d v hj sz hl hnear,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmany.1 hl))).trans hd⟩,
    fun hl => ⟨lost_stop_le d v hj sz hl hnear hwidth,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmany.2 hl))).trans hd⟩⟩

end Sweep

#print axioms Sweep.room_fits

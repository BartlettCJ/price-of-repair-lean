import TagRouting

/-! Finite set packing for the two stages of the one-flip repair criterion. -/

namespace RepairOne

open Set Relation RepairCircuits

variable {X W M : Type*}

abbrev AddressI (X : Type*) := X × Bool
abbrev AddressII (X : Type*) := AddressI X × Bool
abbrev StateI (X W : Type*) := AddressI X × W
abbrev StateII (X W : Type*) := AddressII X × W

/-- Data regions and tags for the finite one-flip criterion. In an address the
coordinates are ordered as data, flag `h`, then flag `g` when present. -/
structure Regions (X W M : Type*) where
  S : M → Set X
  B : M → Set X
  N1S : M → Set X
  N2S : M → Set X
  N1B : M → Set X
  bad : Set W

namespace Regions

variable (r : Regions X W M)

structure Valid : Prop where
  B_N1B : ∀ i, r.B i ⊆ r.N1B i
  N1B_S : ∀ i, r.N1B i ⊆ r.S i
  S_N1S : ∀ i, r.S i ⊆ r.N1S i
  N1S_N2S : ∀ i, r.N1S i ⊆ r.N2S i
  separate : ∀ i j, i ≠ j → Disjoint (r.N2S i) (r.N2S j)

def stageI (i : M) : Set (AddressI X) :=
  r.S i ×ˢ {false} ∪ r.B i ×ˢ {true}

def cleanI (i : M) : Set (StateI X W) := (r.S i ×ˢ {false}) ×ˢ univ

def packedI (i : M) : Set (StateI X W) := (r.B i ×ˢ univ) ×ˢ r.badᶜ

def protectedAddr (i : M) : Set (AddressII X) :=
  (r.N1B i ×ˢ univ) ×ˢ {false} ∪ (r.B i ×ˢ univ) ×ˢ {true}

def unprotected : Set (AddressII X) := (⋃ i, r.protectedAddr i)ᶜ

def outsideB : Set X := (⋃ i, r.B i)ᶜ

private def ordinary (i : M) : Set (StateII X W) :=
  ((r.N1S i ×ˢ {false} ∪ r.S i ×ˢ {true}) ×ˢ {false}) ×ˢ r.badᶜ

private def exceptional (i : M) : Set (StateII X W) :=
  ((r.N2S i ×ˢ univ) ×ˢ {false}) ×ˢ r.bad

private def struckG (i : M) : Set (StateII X W) :=
  ((r.B i ×ˢ univ) ×ˢ {true}) ×ˢ univ

def U (i : M) : Set (StateII X W) := (r.ordinary i ∪ r.exceptional i) ∪ r.struckG i

def V (i : M) : Set (StateII X W) := ((r.S i ×ˢ univ) ×ˢ univ) ×ˢ univ

def F (i : M) : Set (StateII X W) := r.protectedAddr i ×ˢ univ

@[simp] theorem mem_stageI (i : M) (x : X) (h : Bool) :
    (x, h) ∈ r.stageI i ↔ x ∈ if h then r.B i else r.S i := by
  cases h <;> simp [stageI, mem_prod]

@[simp] theorem mem_cleanI (i : M) (x : X) (h : Bool) (w : W) :
    ((x, h), w) ∈ r.cleanI i ↔ x ∈ r.S i ∧ h = false := by
  simp [cleanI, mem_prod]

@[simp] theorem mem_packedI (i : M) (x : X) (h : Bool) (w : W) :
    ((x, h), w) ∈ r.packedI i ↔ x ∈ r.B i ∧ w ∉ r.bad := by
  simp [packedI, mem_prod]

@[simp] theorem mem_protectedAddr (i : M) (x : X) (h g : Bool) :
    ((x, h), g) ∈ r.protectedAddr i ↔ x ∈ if g then r.B i else r.N1B i := by
  cases g <;> simp [protectedAddr, mem_prod]

@[simp] theorem mem_unprotected_false (x : X) (h : Bool) :
    ((x, h), false) ∈ r.unprotected ↔ ∀ i, x ∉ r.N1B i := by
  simp [unprotected]

@[simp] theorem mem_unprotected_true (x : X) (h : Bool) :
    ((x, h), true) ∈ r.unprotected ↔ x ∈ r.outsideB := by
  simp [unprotected, outsideB]

@[simp] theorem mem_F (i : M) (x : X) (h g : Bool) (w : W) :
    (((x, h), g), w) ∈ r.F i ↔ x ∈ if g then r.B i else r.N1B i := by
  simp [F, mem_prod]

@[simp] theorem mem_V (i : M) (x : X) (h g : Bool) (w : W) :
    (((x, h), g), w) ∈ r.V i ↔ x ∈ r.S i := by
  simp [V, mem_prod]

@[simp] theorem mem_U_false (i : M) (x : X) (h : Bool) (w : W) :
    (((x, h), false), w) ∈ r.U i ↔
      (x ∈ (if h then r.S i else r.N1S i) ∧ w ∉ r.bad) ∨
      (x ∈ r.N2S i ∧ w ∈ r.bad) := by
  cases h <;> simp [U, ordinary, exceptional, struckG, mem_prod]

@[simp] theorem mem_U_true (i : M) (x : X) (h : Bool) (w : W) :
    (((x, h), true), w) ∈ r.U i ↔ x ∈ r.B i := by
  simp [U, ordinary, exceptional, struckG, mem_prod]

theorem stageI_data (hr : r.Valid) {i : M} {z : AddressI X} (hz : z ∈ r.stageI i) :
    z.1 ∈ r.S i := by
  rcases z with ⟨x, h⟩
  rw [r.mem_stageI] at hz
  cases h with
  | false => exact hz
  | true => exact hr.N1B_S i (hr.B_N1B i hz)

theorem stageI_disjoint (hr : r.Valid) (i j : M) (h : i ≠ j) :
    Disjoint (r.stageI i) (r.stageI j) :=
  Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hr.separate i j h)
    (hr.N1S_N2S i (hr.S_N1S i (r.stageI_data hr hi)))
    (hr.N1S_N2S j (hr.S_N1S j (r.stageI_data hr hj))))

theorem not_mem_unprotected_of_mem_F {i : M} {z : StateII X W} (hz : z ∈ r.F i) :
    z.1 ∉ r.unprotected := fun hu => hu (Set.mem_iUnion.mpr ⟨i, hz.1⟩)

theorem F_subset_U (hr : r.Valid) (i : M) : r.F i ⊆ r.U i := by
  rintro ⟨⟨⟨x, h⟩, g⟩, w⟩ hz
  rw [r.mem_F] at hz
  cases g with
  | true => exact (r.mem_U_true ..).mpr hz
  | false =>
    rw [r.mem_U_false]
    have hs := hr.N1B_S i hz
    have h1 := hr.S_N1S i hs
    by_cases hw : w ∈ r.bad
    · exact Or.inr ⟨hr.N1S_N2S i h1, hw⟩
    · exact Or.inl ⟨by cases h <;> assumption, hw⟩

theorem F_subset_V (hr : r.Valid) (i : M) : r.F i ⊆ r.V i := by
  rintro ⟨⟨⟨x, h⟩, g⟩, w⟩ hz
  rw [r.mem_F] at hz
  rw [r.mem_V]
  exact hr.N1B_S i (by cases g with
    | false => exact hz
    | true => exact hr.B_N1B i hz)

theorem F_subset_U_inter_V (hr : r.Valid) (i : M) : r.F i ⊆ r.U i ∩ r.V i :=
  fun _ hz => ⟨r.F_subset_U hr i hz, r.F_subset_V hr i hz⟩

theorem U_data (hr : r.Valid) {i : M} {z : StateII X W} (hz : z ∈ r.U i) :
    z.1.1.1 ∈ r.N2S i := by
  rcases z with ⟨⟨⟨x, h⟩, g⟩, w⟩
  cases g with
  | true => exact hr.N1S_N2S i (hr.S_N1S i (hr.N1B_S i (hr.B_N1B i ((r.mem_U_true ..).mp hz))))
  | false =>
    rcases (r.mem_U_false ..).mp hz with ⟨hx, _⟩ | ⟨hx, _⟩
    · apply hr.N1S_N2S i
      cases h with
      | false => exact hx
      | true => exact hr.S_N1S i hx
    · exact hx

theorem U_disjoint (hr : r.Valid) (i j : M) (h : i ≠ j) : Disjoint (r.U i) (r.U j) :=
  Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hr.separate i j h)
    (r.U_data hr hi) (r.U_data hr hj))

theorem V_disjoint (hr : r.Valid) (i j : M) (h : i ≠ j) : Disjoint (r.V i) (r.V j) := by
  apply Set.disjoint_left.mpr
  rintro ⟨⟨⟨x, h⟩, g⟩, w⟩ hi hj
  rw [r.mem_V] at hi hj
  exact Set.disjoint_left.mp (hr.separate i j ‹i ≠ j›)
    (hr.N1S_N2S i (hr.S_N1S i hi)) (hr.N1S_N2S j (hr.S_N1S j hj))

theorem F_disjoint (hr : r.Valid) (i j : M) (h : i ≠ j) : Disjoint (r.F i) (r.F j) :=
  Disjoint.mono (r.F_subset_U hr i) (r.F_subset_U hr j) (r.U_disjoint hr i j h)

private theorem nat_card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem ncard_product {α β : Type*} (s : Set α) (t : Set β) :
    (s ×ˢ t).ncard = s.ncard * t.ncard := by
  simpa only [Nat.card_prod, Set.Nat.card_coe_set_eq] using Nat.card_congr (Equiv.Set.prod s t)

theorem ncard_cleanI (i : M) : (r.cleanI i).ncard = (r.S i).ncard * Nat.card W := by
  simp [cleanI, ncard_product, Set.ncard_univ]

theorem ncard_packedI (i : M) :
    (r.packedI i).ncard = (r.B i).ncard * 2 * (r.badᶜ).ncard := by
  simp only [packedI, ncard_product, Set.ncard_univ, nat_card_bool]

theorem ncard_V (i : M) : (r.V i).ncard = 4 * (r.S i).ncard * Nat.card W := by
  simp only [V, ncard_product, Set.ncard_univ, nat_card_bool]
  rw [← show 2 * 2 = 4 from rfl]
  ac_rfl

theorem ncard_U [Finite X] [Finite W] (i : M) : (r.U i).ncard =
    ((r.N1S i).ncard + (r.S i).ncard) * (r.badᶜ).ncard +
      2 * (r.N2S i).ncard * r.bad.ncard + 2 * (r.B i).ncard * Nat.card W := by
  have h01 : Disjoint ({false} : Set Bool) {true} :=
    Set.disjoint_singleton.mpr Bool.false_ne_true
  have hbad : Disjoint (r.ordinary i) (r.exceptional i) :=
    Set.disjoint_prod.mpr (Or.inr disjoint_compl_left)
  have hflag : Disjoint (r.ordinary i ∪ r.exceptional i) (r.struckG i) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_prod.mpr (Or.inl (Set.disjoint_prod.mpr (Or.inr h01))),
      Set.disjoint_prod.mpr (Or.inl (Set.disjoint_prod.mpr (Or.inr h01)))⟩
  have hh : Disjoint (r.N1S i ×ˢ {false}) (r.S i ×ˢ {true}) :=
    Set.disjoint_prod.mpr (Or.inr h01)
  rw [U, Set.ncard_union_eq hflag, Set.ncard_union_eq hbad]
  simp only [ordinary, exceptional, struckG, ncard_product, Set.ncard_union_eq hh,
    Set.ncard_singleton, Nat.mul_one, Set.ncard_univ, nat_card_bool]
  ac_rfl

/-- Stage I places clean inputs into the inner data region with an ordinary tag. -/
theorem pack_stageI [Finite X] [Finite W] (hr : r.Valid) (i : M)
    (hvol : (r.S i).ncard * Nat.card W ≤ (r.B i).ncard * 2 * (r.badᶜ).ncard) :
    ∃ p : Equiv.Perm (StateI X W), (∀ z, z.1 ∉ r.stageI i → p z = z) ∧
      Set.MapsTo p (r.cleanI i) (r.packedI i) := by
  let D := (r.stageI i).prod (univ : Set W)
  have hclean : r.cleanI i ⊆ D := fun _ hz => ⟨Or.inl hz.1, mem_univ _⟩
  have hpacked : r.packedI i ⊆ D := by
    rintro ⟨⟨x, h⟩, w⟩ hz
    have hb := ((r.mem_packedI ..).mp hz).1
    refine ⟨(r.mem_stageI ..).mpr ?_, mem_univ _⟩
    cases h with
    | false => exact hr.N1B_S i (hr.B_N1B i hb)
    | true => exact hb
  have hcard : (r.cleanI i).ncard ≤ (r.packedI i).ncard := by
    rwa [r.ncard_cleanI, r.ncard_packedI]
  have hunit (P : Unit → Set (StateI X W)) : ∀ i j, i ≠ j → Disjoint (P i) (P j) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  obtain ⟨p, hfix, hmap⟩ := exists_perm_mapsTo D (fun _ => r.cleanI i) (fun _ => r.packedI i)
    (fun _ => hclean) (fun _ => hpacked) (hunit _) (hunit _) (fun _ => hcard)
  exact ⟨p, fun _ hz => hfix _ (fun hD => hz hD.1), hmap ()⟩

private theorem diff_protected_subset (P : M → Set (StateII X W))
    (hF : ∀ i, r.F i ⊆ P i) (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (i : M) :
    P i \ r.F i ⊆ r.unprotected.prod univ := by
  classical
  intro z hz
  refine ⟨?_, mem_univ _⟩
  change z.1 ∉ ⋃ j, r.protectedAddr j
  intro hzall
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzall
  have hjF : z ∈ r.F j := ⟨hj, mem_univ _⟩
  by_cases hij : i = j
  · subst j
    exact hz.2 hjF
  · exact Set.disjoint_left.mp (hP i j hij) hz.1 (hF j hjF)

/-- Stage II places all possibly disturbed inputs in their target data sets and
fixes every point of every protected fibre. -/
theorem pack_stageII [Finite X] [Finite W] (hr : r.Valid)
    (hvol : ∀ i, ((r.N1S i).ncard + (r.S i).ncard) * (r.badᶜ).ncard +
      2 * (r.N2S i).ncard * r.bad.ncard + 2 * (r.B i).ncard * Nat.card W ≤
      4 * (r.S i).ncard * Nat.card W) :
    ∃ p : Equiv.Perm (StateII X W), (∀ z, z.1 ∉ r.unprotected → p z = z) ∧
      ∀ i, Set.MapsTo p (r.U i) (r.V i) := by
  classical
  let U' := fun i => r.U i \ r.F i
  let V' := fun i => r.V i \ r.F i
  have hcard (i : M) : (U' i).ncard ≤ (V' i).ncard := by
    have h := hvol i
    rw [← r.ncard_U, ← r.ncard_V] at h
    exact Nat.le_of_add_le_add_right (by
      rwa [Set.ncard_diff_add_ncard_of_subset (r.F_subset_U hr i),
        Set.ncard_diff_add_ncard_of_subset (r.F_subset_V hr i)])
  obtain ⟨p, hfix, hmap⟩ := exists_perm_mapsTo (r.unprotected.prod univ) U' V'
    (r.diff_protected_subset r.U (r.F_subset_U hr) (r.U_disjoint hr))
    (r.diff_protected_subset r.V (r.F_subset_V hr) (r.V_disjoint hr))
    (fun i j h => Disjoint.mono diff_subset diff_subset (r.U_disjoint hr i j h))
    (fun i j h => Disjoint.mono diff_subset diff_subset (r.V_disjoint hr i j h)) hcard
  have hp : ∀ z, z.1 ∉ r.unprotected → p z = z := fun _ hz => hfix _ (fun h => hz h.1)
  refine ⟨p, hp, ?_⟩
  intro i z hz
  by_cases hF : z ∈ r.F i
  · rw [hp z (r.not_mem_unprotected_of_mem_F hF)]
    exact r.F_subset_V hr i hF
  · exact (hmap i (show z ∈ U' i from ⟨hz, hF⟩)).1

/-- The flag-true vertices can descend to the connected flag-false data region. -/
theorem stageI_connected (hr : r.Valid) (R : X → X → Prop) (i : M)
    (hS : ∀ x ∈ r.S i, ∀ y ∈ r.S i,
      ReflTransGen (fun u v => u ∈ r.S i ∧ v ∈ r.S i ∧ R u v) x y) :
    ∀ p ∈ r.stageI i, ∀ q ∈ r.stageI i,
      ReflTransGen (fun u v => u ∈ r.stageI i ∧ v ∈ r.stageI i ∧ ProductEdge R Ne u v) p q := by
  let Step : AddressI X → AddressI X → Prop :=
    fun u v => u ∈ r.stageI i ∧ v ∈ r.stageI i ∧ ProductEdge R Ne u v
  have lower (x : X) (hx : x ∈ r.S i) : (x, false) ∈ r.stageI i := (r.mem_stageI ..).mpr hx
  have vertical (x : X) (s t : Bool) (hs : (x, s) ∈ r.stageI i) (ht : (x, t) ∈ r.stageI i) :
      ReflTransGen Step (x, s) (x, t) := by
    by_cases h : s = t
    · subst t
      exact .refl
    · exact .single ⟨hs, ht, Or.inr ⟨rfl, h⟩⟩
  rintro ⟨x, s⟩ hs ⟨y, t⟩ ht
  have hx := r.stageI_data hr hs
  have hy := r.stageI_data hr ht
  have horizontal : ReflTransGen Step (x, false) (y, false) :=
    ReflTransGen.lift (fun z => (z, false))
      (fun _ _ h => ⟨lower _ h.1, lower _ h.2.1, Or.inl ⟨h.2.2, rfl⟩⟩) (hS x hx y hy)
  exact (vertical x s false hs (lower x hx)).trans
    (horizontal.trans (vertical y false t (lower y hy) ht))

/-- Every unprotected address can reach the `g = true` slice. On that slice both
values of `h` are allowed over the common complement of the inner regions. -/
theorem unprotected_connected (hr : r.Valid) (R : X → X → Prop)
    (hB : ∀ x ∈ r.outsideB, ∀ y ∈ r.outsideB,
      ReflTransGen (fun u v => u ∈ r.outsideB ∧ v ∈ r.outsideB ∧ R u v) x y) :
    ∀ p ∈ r.unprotected, ∀ q ∈ r.unprotected,
      ReflTransGen (fun u v => u ∈ r.unprotected ∧ v ∈ r.unprotected ∧
        ProductEdge (ProductEdge R Ne) Ne u v) p q := by
  let Step : AddressII X → AddressII X → Prop :=
    fun u v => u ∈ r.unprotected ∧ v ∈ r.unprotected ∧ ProductEdge (ProductEdge R Ne) Ne u v
  have outside (x : X) (h g : Bool) (hz : ((x, h), g) ∈ r.unprotected) : x ∈ r.outsideB := by
    cases g with
    | true => exact (r.mem_unprotected_true ..).mp hz
    | false =>
      have hn := (r.mem_unprotected_false ..).mp hz
      change x ∉ ⋃ i, r.B i
      intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hn i (hr.B_N1B i hi)
  have vertical (z : AddressI X) (s t : Bool)
      (hs : (z, s) ∈ r.unprotected) (ht : (z, t) ∈ r.unprotected) :
      ReflTransGen Step (z, s) (z, t) := by
    by_cases h : s = t
    · subst t
      exact .refl
    · exact .single ⟨hs, ht, Or.inr ⟨rfl, h⟩⟩
  have flags : ∀ s ∈ (univ : Set Bool), ∀ t ∈ (univ : Set Bool),
      ReflTransGen (fun u v => u ∈ (univ : Set Bool) ∧ v ∈ (univ : Set Bool) ∧ u ≠ v) s t := by
    intro s hs t ht
    by_cases h : s = t
    · subst t
      exact .refl
    · exact .single ⟨hs, ht, h⟩
  rintro ⟨⟨x, h⟩, s⟩ hs ⟨⟨y, k⟩, t⟩ ht
  have hx := outside x h s hs
  have hy := outside y k t ht
  have hxs := (r.mem_unprotected_true x h).mpr hx
  have hys := (r.mem_unprotected_true y k).mpr hy
  have horizontal : ReflTransGen Step ((x, h), true) ((y, k), true) :=
    ReflTransGen.lift (fun z => (z, true)) (fun u v e =>
      ⟨(r.mem_unprotected_true u.1 u.2).mpr e.1.1,
        (r.mem_unprotected_true v.1 v.2).mpr e.2.1.1, Or.inl ⟨e.2.2, rfl⟩⟩)
      (product_connected r.outsideB univ R Ne hB flags (x, h) ⟨hx, mem_univ _⟩
        (y, k) ⟨hy, mem_univ _⟩)
  exact (vertical (x, h) s true hs hxs).trans (horizontal.trans (vertical (y, k) true t hys ht))

end Regions
end RepairOne

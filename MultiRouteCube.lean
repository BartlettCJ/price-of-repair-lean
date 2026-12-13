import MultiRouteSets
import PackingVolume

/-! Paths through balls and through two adjacent weight layers of the tag cube. -/

namespace RepairMulti

open RepairPacking RepairCircuits Relation Set

variable {n : ℕ}

abbrev CubeWithin (D : Set (Word n)) (a b : Word n) : Prop :=
  ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ CubeEdge u v) a b

theorem cubeEdge_symm {α : Type*} {x y : α → Bool} (h : CubeEdge x y) : CubeEdge y x :=
  ⟨h.choose, h.choose_spec.1.symm, fun i hi => (h.choose_spec.2 i hi).symm⟩

theorem CubeWithin.symm {D : Set (Word n)} {a b : Word n} (h : CubeWithin D a b) :
    CubeWithin D b a :=
  ReflTransGen.symmetric (r := fun u v => u ∈ D ∧ v ∈ D ∧ CubeEdge u v)
    (fun _ _ e => ⟨e.2.1, e.1, cubeEdge_symm e.2.2⟩) h

private def ones (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i = true

private def ofOnes (s : Finset (Fin n)) : Word n := fun i => decide (i ∈ s)

private theorem weight_eq (w : Word n) : weight w = (ones w).card := by
  simp [weight, dist, ones]

private theorem ofOnes_ones (w : Word n) : ofOnes (ones w) = w := by
  funext i
  simp [ofOnes, ones]

private theorem weight_ofOnes (s : Finset (Fin n)) : weight (ofOnes s) = s.card := by
  rw [weight_eq]
  congr 1
  ext i
  simp [ones, ofOnes]

private theorem insert_edge (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    CubeEdge (ofOnes s) (ofOnes (insert i s)) := by
  refine ⟨i, by simp [ofOnes, hi], ?_⟩
  intro j hj
  simp [ofOnes, Finset.mem_insert, hj]

theorem weight_word_exists (k : ℕ) (hk : k ≤ n) : ∃ w : Word n, weight w = k := by
  have hp : 0 < (Finset.univ.filter (fun w : Word n => dist w zero = k)).card := by
    rw [card_layer]
    exact Nat.choose_pos hk
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

theorem ball_connected (k : ℕ) {a b : Word n} (ha : weight a ≤ k) (hb : weight b ≤ k) :
    CubeWithin {u | weight u ≤ k} a b := by
  let D : Set (Word n) := {u | weight u ≤ k}
  have walk (s : Finset (Fin n)) : s.card ≤ k → CubeWithin D (ofOnes ∅) (ofOnes s) := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => .refl
    | @insert i s hi ih =>
      intro hs
      rw [Finset.card_insert_of_not_mem hi] at hs
      have hsc : s.card ≤ k := by omega
      refine (ih hsc).tail ⟨?_, ?_, insert_edge s i hi⟩
      · simpa only [D, mem_setOf_eq, weight_ofOnes] using hsc
      · simpa only [D, mem_setOf_eq, weight_ofOnes, Finset.card_insert_of_not_mem hi] using hs
  have hwalk (w : Word n) (hw : weight w ≤ k) : CubeWithin D (ofOnes ∅) w := by
    rw [← ofOnes_ones w]
    exact walk (ones w) (by rwa [← weight_eq])
  exact (hwalk a ha).symm.trans (hwalk b hb)

private theorem band_same_layer (t : ℕ) (a b : Finset (Fin n))
    (ha : a.card = t) (hb : b.card = t) :
    CubeWithin {u | t ≤ weight u ∧ weight u ≤ t + 1} (ofOnes a) (ofOnes b) := by
  let D : Set (Word n) := {u | t ≤ weight u ∧ weight u ≤ t + 1}
  generalize hd : (a \ b).card = d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases heq : a = b
    · subst a
      exact .refl
    have hab : ¬ a ⊆ b := fun hs => heq (Finset.eq_of_subset_of_card_le hs (hb.trans ha.symm).le)
    have hba : ¬ b ⊆ a := fun hs => heq (Finset.eq_of_subset_of_card_le hs (ha.trans hb.symm).le).symm
    obtain ⟨i, hib, hia⟩ := Finset.not_subset.mp hba
    obtain ⟨j, hja, hjb⟩ := Finset.not_subset.mp hab
    let c := insert i (a.erase j)
    have hic : i ∉ a.erase j := fun hi => hia (Finset.mem_of_mem_erase hi)
    have hc : c.card = t := by
      rw [Finset.card_insert_of_not_mem hic, Finset.card_erase_add_one hja, ha]
    have hjc : j ∉ c := by
      have hji : j ≠ i := fun he => hjb (he.symm ▸ hib)
      simp [c, hji]
    have hci : insert j c = insert i a := by
      rw [Finset.insert_comm, Finset.insert_erase hja]
    have hcdiff : c \ b = (a \ b).erase j := by
      ext q
      simp only [c, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hq, hqb⟩
        · exact (hqb hib).elim
        · exact ⟨hq.1, hq.2, hqb⟩
      · rintro ⟨hqj, hqa, hqb⟩
        exact ⟨Or.inr ⟨hqj, hqa⟩, hqb⟩
    have hcd : (c \ b).card < d := by
      rw [hcdiff, ← hd]
      exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hja, hjb⟩)
    have haD : ofOnes a ∈ D := by simp [D, weight_ofOnes, ha]
    have hcD : ofOnes c ∈ D := by simp [D, weight_ofOnes, hc]
    have hiD : ofOnes (insert i a) ∈ D := by
      simp [D, weight_ofOnes, Finset.card_insert_of_not_mem hia, ha]
    have hstep : CubeEdge (ofOnes (insert i a)) (ofOnes c) :=
      cubeEdge_symm (hci ▸ insert_edge c j hjc)
    exact ReflTransGen.head ⟨haD, hiD, insert_edge a i hia⟩
      (ReflTransGen.head ⟨hiD, hcD, hstep⟩ (ih _ hcd _ hc rfl))

/-- Each upper-layer vertex can remove one bit, and the lower layer permits
exchanging a one and zero through the upper layer. -/
theorem band_connected (t : ℕ) {a b : Word n}
    (ha : t ≤ weight a ∧ weight a ≤ t + 1) (hb : t ≤ weight b ∧ weight b ≤ t + 1) :
    CubeWithin {u | t ≤ weight u ∧ weight u ≤ t + 1} a b := by
  let D : Set (Word n) := {u | t ≤ weight u ∧ weight u ≤ t + 1}
  have descend (w : Word n) (hw : w ∈ D) : ∃ s : Finset (Fin n),
      s.card = t ∧ CubeWithin D w (ofOnes s) := by
    by_cases h : weight w = t
    · refine ⟨ones w, (weight_eq w).symm.trans h, ?_⟩
      rw [ofOnes_ones]
    · have hupper : weight w = t + 1 := by
        change t ≤ weight w ∧ weight w ≤ t + 1 at hw
        omega
      have hn : 0 < (ones w).card := by rw [← weight_eq, hupper]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
      let s := (ones w).erase i
      have hs : s.card = t := by
        have he := Finset.card_erase_add_one hi
        rw [← weight_eq, hupper] at he
        exact Nat.add_right_cancel he
      have edge : CubeEdge (ofOnes s) w := by
        have hinsert : insert i s = ones w := Finset.insert_erase hi
        rw [← ofOnes_ones w, ← hinsert]
        exact insert_edge s i (Finset.not_mem_erase i _)
      exact ⟨s, hs, .single ⟨hw, by simp [D, weight_ofOnes, hs], cubeEdge_symm edge⟩⟩
  obtain ⟨sa, hsa, hpa⟩ := descend a ha
  obtain ⟨sb, hsb, hpb⟩ := descend b hb
  exact hpa.trans ((band_same_layer t sa sb hsa hsb).trans hpb.symm)

theorem annulus_connected (j : ℕ) {a b : Word n} (ha : a ∈ annulus n j) (hb : b ∈ annulus n j) :
    CubeWithin (annulus n j) a b :=
  ReflTransGen.mono (fun _ _ e => ⟨(mem_annulus _).mpr e.1, (mem_annulus _).mpr e.2.1, e.2.2⟩)
    (band_connected (4 * j) ((mem_annulus _).mp ha) ((mem_annulus _).mp hb))

theorem annulus_edge (j : ℕ) (h : 4 * j + 1 ≤ n) :
    ∃ a b : Word n, a ∈ annulus n j ∧ b ∈ annulus n j ∧ CubeEdge a b := by
  obtain ⟨a, ha⟩ := weight_word_exists (4 * j) (by omega : 4 * j ≤ n)
  have hl : (ones a).card < (Finset.univ : Finset (Fin n)).card := by
    simp only [← weight_eq, ha, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_not_mem_of_card_lt_card hl
  let b := ofOnes (insert i (ones a))
  have hb : weight b = 4 * j + 1 := by
    rw [weight_ofOnes, Finset.card_insert_of_not_mem hi, ← weight_eq, ha]
  exact ⟨a, b, (mem_annulus _).mpr (by omega), (mem_annulus _).mpr (by omega),
    by simpa only [ofOnes_ones] using insert_edge (ones a) i hi⟩

end RepairMulti

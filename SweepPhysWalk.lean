import SweepPhysLayout
import EdgeLogic

/-! Convert visible difference counts into exact-length walks. The final
branch of the compiler uses one central step and ordinary steps thereafter. -/
namespace Sweep

open Repair RepairPacking Finset

section Gap
variable {α β : Type} [Fintype α] [DecidableEq α]

def differences (x y : Bits α) : Finset α := univ.filter fun i => x i ≠ y i
def gap (x y : Bits α) : ℕ := (differences x y).card

omit [DecidableEq α] in
@[simp] theorem mem_differences {x y : Bits α} {i : α} :
    i ∈ differences x y ↔ x i ≠ y i := by simp [differences]

omit [DecidableEq α] in
@[simp] theorem gap_self (x : Bits α) : gap x x = 0 := by simp [gap, differences]

omit [DecidableEq α] in
theorem eq_of_gap_zero {x y : Bits α} (h : gap x y = 0) : x = y := by
  have e := Finset.card_eq_zero.mp h
  funext i
  have hi : i ∉ differences x y := by simp [e]
  simpa only [mem_differences, not_not] using hi

theorem gap_triangle (x y z : Bits α) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simpa only [mem_union, mem_differences] using (mem_differences.mp hi).ne_or_ne (y i) |>.imp_right Ne.symm

omit [DecidableEq α] in
theorem gap_sum [Fintype β] [DecidableEq β] (x y : Bits (α ⊕ β)) :
    gap x y = gap (x ∘ Sum.inl) (y ∘ Sum.inl) + gap (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  have e : differences x y =
      (differences (x ∘ Sum.inl) (y ∘ Sum.inl)).disjSum
        (differences (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
    ext i; cases i <;> simp
  simp [gap, e]

omit [DecidableEq α] in
theorem gap_le_changes [DecidableEq β] (e : α ↪ β) (x y : Bits β) (l : List β)
    (h : ∀ i, e i ∉ l → x (e i) = y (e i)) :
    gap (x ∘ e) (y ∘ e) ≤ l.length := by
  refine (Finset.card_le_card_of_injOn e (t := l.toFinset) ?_ e.injective.injOn).trans
    (List.toFinset_card_le l)
  exact fun i hi => List.mem_toFinset.mpr (by_contra fun hn => mem_differences.mp hi (h i hn))

theorem gap_le_one {x y : Bits α} (i : α) (h : ∀ j, j ≠ i → x j = y j) :
    gap x y ≤ 1 := by
  simpa using gap_le_changes (Function.Embedding.refl α) x y [i] (by simpa using h)

private theorem gap_correct_one {x y : Bits α} (h : 0 < gap x y) :
    ∃ z, gap x z ≤ 1 ∧ gap z y + 1 = gap x y := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  let z := Function.update x i (y i)
  have hz : differences z y = (differences x y).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [z]
    · simp [z, Function.update_of_ne hj, hj]
  exact ⟨z, gap_le_one i (by intro j hj; simp [z, Function.update_of_ne hj]),
    by simp only [gap, hz, card_erase_add_one hi]⟩

theorem gap_split (s : ℕ) (x y : Bits α) :
    ∃ z, gap x z ≤ s ∧ gap z y ≤ gap x y - s := by
  induction s generalizing x with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ s ih =>
    by_cases h : 0 < gap x y
    · obtain ⟨z, hz, he⟩ := gap_correct_one h
      obtain ⟨v, hv, hy⟩ := ih z
      have ht := gap_triangle x z v
      exact ⟨v, by omega, by omega⟩
    · exact ⟨x, by simp, by omega⟩
end Gap

variable {m b k l q : ℕ}

def addrEmbed : AddrCoord m b ↪ Wire m b k l q := ⟨addrWire, fun _ _ => addrWire_eq _ _ |>.mp⟩
def tagEmbed : TagCoord k l q ↪ Wire m b k l q := ⟨tagWire, fun _ _ => tagWire_eq _ _ |>.mp⟩

@[simp] theorem addrEmbed_apply (i : AddrCoord m b) :
    addrEmbed (k := k) (l := l) (q := q) i = addrWire i := rfl

@[simp] theorem tagEmbed_apply (i : TagCoord k l q) :
    tagEmbed (m := m) (b := b) i = tagWire i := rfl

theorem addrGap (a d : Addr m b) : gap (addrBits a) (addrBits d) = addrDist a d := by
  rw [gap_sum]; rfl

theorem tagGap (a d : Tag k l q) : gap (tagBits a) (tagBits d) =
    dist a.1 d.1 + (dist a.2.1 d.2.1 + dist a.2.2 d.2.2) := by
  rw [gap_sum, gap_sum]; rfl

theorem H_of_gap {c : ℕ} {x y : Point m b k l q}
    (ha : gap (addrBits x.1) (addrBits y.1) ≤ 1 ∨
      (RepairMulti.weight x.2.1 = c ∧ RepairMulti.weight y.2.1 = c ∧
        gap (addrBits x.1) (addrBits y.1) ≤ 2))
    (ht : gap (tagBits x.2) (tagBits y.2) ≤ 2) : H c x y := by
  rw [addrGap] at ha
  rw [tagGap] at ht
  have v₁ := RepairMulti.weight_le_add_dist x.2.1 y.2.1
  have v₂ := RepairMulti.weight_le_add_dist y.2.1 x.2.1
  have y₁ := RepairMulti.weight_le_add_dist x.2.2.1 y.2.2.1
  have y₂ := RepairMulti.weight_le_add_dist y.2.2.1 x.2.2.1
  rw [dist_comm y.2.1 x.2.1] at v₂
  rw [dist_comm y.2.2.1 x.2.2.1] at y₂
  exact ⟨by omega, by omega, by omega, by omega, ha⟩

theorem walk_head {X : Type} {R : X → X → Prop} {n : ℕ} {x y z : X}
    (h : R x y) (w : FaultLayers.Walk R n y z) : FaultLayers.Walk R (n+1) x z := by
  induction w with
  | nil => exact .step (.nil _) h
  | step _ h' ih => exact .step (ih h) h'

theorem bounded_walk {c n : ℕ} {x y : Point m b k l q}
    (ha : gap (addrBits x.1) (addrBits y.1) ≤ n)
    (ht : gap (tagBits x.2) (tagBits y.2) ≤ 2*n) :
    FaultLayers.Walk (H c) n x y := by
  induction n generalizing x with
  | zero =>
    have he : x = y := Prod.ext
      (by simpa using congrArg bitsAddr (eq_of_gap_zero (Nat.eq_zero_of_le_zero ha)))
      (by simpa using congrArg bitsTag (eq_of_gap_zero (Nat.eq_zero_of_le_zero (by simpa using ht))))
    subst x
    exact .nil _
  | succ n ih =>
    obtain ⟨a, ha₁, ha₂⟩ := gap_split 1 (addrBits x.1) (addrBits y.1)
    obtain ⟨t, ht₁, ht₂⟩ := gap_split 2 (tagBits x.2) (tagBits y.2)
    let z : Point m b k l q := (bitsAddr a, bitsTag t)
    refine walk_head (y := z) (H_of_gap (.inl ?_) ?_) (ih (x := z) ?_ ?_)
    · simpa [z] using ha₁
    · simpa [z] using ht₁
    · simp [z]; omega
    · simp [z]; omega

theorem central_walk {c n : ℕ} {x y : Point m b k l q}
    (ha : gap (addrBits x.1) (addrBits y.1) ≤ n+2)
    (ht : gap (tagBits x.2) (tagBits y.2) ≤ 2)
    (hx : RepairMulti.weight x.2.1 = c) (hy : RepairMulti.weight y.2.1 = c) :
    FaultLayers.Walk (H c) (n+1) x y := by
  obtain ⟨a, ha₁, ha₂⟩ := gap_split 2 (addrBits x.1) (addrBits y.1)
  let z : Point m b k l q := (bitsAddr a, y.2)
  refine walk_head (y := z) (H_of_gap (.inr ⟨hx, hy, ?_⟩) ht)
    (bounded_walk (x := z) (y := y) ?_ ?_)
  · simpa [z] using ha₁
  · simp [z]; omega
  · simp [z]

theorem walk_on_hits {c : ℕ} {x y : Bits (Wire m b k l q)} {hits : List (Wire m b k l q)}
    (h : ∀ j, j ≠ borrowed → j ∉ hits → x j = y j) :
    FaultLayers.Walk (H c) hits.length (observe x) (observe y) := by
  apply bounded_walk
  · simpa [addrOf] using gap_le_changes addrEmbed x y hits fun i => h _ (addrWire_ne_borrowed i)
  · have ht := gap_le_changes tagEmbed x y hits fun i => h _ (tagWire_ne_borrowed i)
    simpa [tagOf] using ht.trans (by omega : hits.length ≤ 2*hits.length)

theorem tagEdge_along {x y : Tag k l q} (h : TagEdge x y) :
    ∃ i, Along i (tagBits x) (tagBits y) := by
  rcases h with ⟨⟨i, hi, hr⟩, he⟩ | ⟨he, ⟨⟨i, hi, hr⟩, hz⟩ | ⟨hy, i, hi, hr⟩⟩
  · refine ⟨.inl i, hi, ?_⟩
    rintro (j | (j | j)) hj
    · exact hr j (by simpa using hj)
    · exact congrFun (congrArg Prod.fst he) j
    · exact congrFun (congrArg Prod.snd he) j
  · refine ⟨.inr (.inl i), hi, ?_⟩
    rintro (j | (j | j)) hj
    · exact congrFun he j
    · exact hr j (by simpa using hj)
    · exact congrFun hz j
  · refine ⟨.inr (.inr i), hi, ?_⟩
    rintro (j | (j | j)) hj
    · exact congrFun he j
    · exact congrFun hy j
    · exact hr j (by simpa using hj)

theorem addrEdge_along {a d : Addr m b} (h : addrDist a d = 1) :
    ∃ i, Along i (addrBits a) (addrBits d) := by
  have he : dist a.1 d.1 + dist a.2 d.2 = 1 := h
  by_cases hh : dist a.1 d.1 = 0
  · have he' : dist a.2 d.2 = 1 := by omega
    obtain ⟨i, hi, hr⟩ := dist_eq_one.mp he'
    refine ⟨.inr i, hi, ?_⟩
    rintro (j | j) hj
    · exact congrFun (dist_eq_zero.mp hh) j
    · exact hr j (by simpa using hj)
  · have he' : dist a.1 d.1 = 1 := by omega
    have hh' : dist a.2 d.2 = 0 := by omega
    obtain ⟨i, hi, hr⟩ := dist_eq_one.mp he'
    refine ⟨.inl i, hi, ?_⟩
    rintro (j | j) hj
    · exact hr j (by simpa using hj)
    · exact congrFun (dist_eq_zero.mp hh') j

end Sweep

import SweepPhysWalk

namespace Sweep

open Repair
variable {m b k l q : ℕ}

def controls (A : AddrCoord m b → Prop) (T : TagCoord k l q → Prop) :
    Wire m b k l q → Prop :=
  fun j => (∃ i, A i ∧ addrWire i = j) ∨ (∃ i, T i ∧ tagWire i = j)

@[simp] theorem controls_addr (A : AddrCoord m b → Prop) (T : TagCoord k l q → Prop) (i) :
    controls A T (addrWire i) ↔ A i := by simp [controls]

@[simp] theorem controls_tag (A : AddrCoord m b → Prop) (T : TagCoord k l q → Prop) (i) :
    controls A T (tagWire i) ↔ T i := by simp [controls]

@[simp] theorem controls_borrowed (A : AddrCoord m b → Prop) (T : TagCoord k l q → Prop) :
    ¬ controls A T borrowed := by simp [controls]

theorem controls_spec (A : AddrCoord m b → Prop) (T : TagCoord k l q → Prop)
    (s : Bits (Wire m b k l q)) (a : Bits (AddrCoord m b)) (v : Bits (TagCoord k l q)) :
    (∀ j, controls A T j → s j = liftBits a v false j) ↔
      (∀ i, A i → addrOf s i = a i) ∧ (∀ i, T i → tagOf s i = v i) := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [addrOf] using h (addrWire i) (by simpa using hi),
      fun i hi => by simpa [tagOf] using h (tagWire i) (by simpa using hi)⟩
  · rintro ⟨ha, hv⟩ j (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · simpa [addrOf] using ha i hi
    · simpa [tagOf] using hv i hi

abbrev Flat (m b k l q : ℕ) := Bits (AddrCoord m b) × Bits (TagCoord k l q)

def flatten : Point m b k l q ≃ Flat m b k l q where
  toFun x := (addrBits x.1, tagBits x.2)
  invFun x := (bitsAddr x.1, bitsTag x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem flatten_observe (s : Bits (Wire m b k l q)) :
    flatten (observe s) = (addrOf s, tagOf s) :=
  Prod.ext (addrBits_bitsAddr _) (tagBits_bitsTag _)

theorem flatten_swap (a d x : Point m b k l q) :
    flatten (Equiv.swap a d x) = Equiv.swap (flatten a) (flatten d) (flatten x) := by
  classical
  by_cases ha : x = a
  · subst x; simp
  · by_cases hd : x = d
    · subst x; simp
    · rw [Equiv.swap_apply_of_ne_of_ne ha hd,
        Equiv.swap_apply_of_ne_of_ne (fun h => ha (flatten.injective h))
          (fun h => hd (flatten.injective h))]

noncomputable def tagTest (a : Bits (AddrCoord m b)) (u v : Bits (TagCoord k l q))
    (s : Bits (Wire m b k l q)) : Bool := bit (addrOf s = a ∧ PairAt u v (tagOf s))

noncomputable def turnTest (u : Bits (TagCoord k l q)) (s : Bits (Wire m b k l q)) : Bool :=
  bit (tagOf s = u)

noncomputable def linkTest (a d : Bits (AddrCoord m b)) (u v : Bits (TagCoord k l q))
    (s : Bits (Wire m b k l q)) : Bool := bit (PairAt a d (addrOf s) ∧ PairAt u v (tagOf s))

theorem tagCell {u v : Bits (TagCoord k l q)} {t : TagCoord k l q}
    (h : Along t u v) (a : Bits (AddrCoord m b)) :
    ∃ p, Cell p (tagWire t) borrowed (controls (fun _ => True) (· ≠ t)) (tagTest a u v) := by
  apply makeCell _ _ _ (liftBits a u false) _
  · simp
  · simp
  · simp
  · intro s
    rw [controls_spec, tagTest, bit_iff, h.pair]
    simp [funext_iff]

theorem turnCell (i : AddrCoord m b) (u : Bits (TagCoord k l q)) :
    ∃ p, Cell p (addrWire i) borrowed (controls (fun _ => False) (fun _ => True)) (turnTest u) := by
  apply makeCell _ _ _ (liftBits (fun _ => false) u false) _
  · simp
  · simp
  · simp
  · intro s
    rw [controls_spec, turnTest, bit_iff]
    simp [funext_iff]

theorem linkCell {a d : Bits (AddrCoord m b)} {i : AddrCoord m b} (ha : Along i a d)
    {u v : Bits (TagCoord k l q)} {t : TagCoord k l q} (ht : Along t u v) :
    ∃ p, Cell p (tagWire t) borrowed (controls (· ≠ i) (· ≠ t)) (linkTest a d u v) := by
  apply makeCell _ _ _ (liftBits a u false) _
  · simp
  · simp
  · simp
  · intro s
    rw [controls_spec, linkTest, bit_iff, ha.pair, ht.pair]

theorem tagCell_exact {u v : Tag k l q} {t : TagCoord k l q}
    (ht : Along t (tagBits u) (tagBits v)) (a : Addr m b) {p : Gates (Wire m b k l q)}
    (hp : Cell p (tagWire t) borrowed (controls (fun _ => True) (· ≠ t))
      (tagTest (addrBits a) (tagBits u) (tagBits v))) (s : Bits (Wire m b k l q)) :
    observe (run p s) = Equiv.swap (a, u) (a, v) (observe s) := by
  classical
  apply flatten.injective
  rw [flatten_swap, hp.exactRun, flatten_observe, flatten_observe]
  simp only [addrOf_toggle_tag, tagOf_toggle_tag]
  by_cases ha : addrOf s = addrBits a
  · by_cases hu : tagOf s = tagBits u
    · simp [flatten, ha, hu, tagTest, PairAt, ht.flip]
    · by_cases hv : tagOf s = tagBits v
      · simp [flatten, ha, hv, tagTest, PairAt, ht.symm.flip]
      · simp [flatten, ha, hu, hv, tagTest, PairAt, Equiv.swap_apply_def]
  · simp [flatten, ha, tagTest, PairAt, Equiv.swap_apply_def]

noncomputable def turn (i : AddrCoord m b) (u : Bits (TagCoord k l q))
    (x : Flat m b k l q) : Flat m b k l q :=
  (toggle i (bit (x.2 = u)) x.1, x.2)

noncomputable def link (t : TagCoord k l q) (a d : Bits (AddrCoord m b))
    (u v : Bits (TagCoord k l q)) (x : Flat m b k l q) : Flat m b k l q :=
  (x.1, toggle t (bit (PairAt a d x.1 ∧ PairAt u v x.2)) x.2)

theorem double_action {a d : Bits (AddrCoord m b)} {i : AddrCoord m b} (ha : Along i a d)
    {u v : Bits (TagCoord k l q)} {t : TagCoord k l q} (ht : Along t u v)
    (x : Flat m b k l q) :
    link t a d u v (turn i u (link t a d u v (turn i u x))) =
      (Equiv.swap (a, u) (d, u) * Equiv.swap (a, v) (d, v) : Equiv.Perm (Flat m b k l q)) x := by
  classical
  obtain ⟨s, w⟩ := x
  have e := ht.ne
  have ed := ha.ne
  by_cases hs : PairAt a d s
  · by_cases hw : PairAt u v w
    · rcases hs with rfl | rfl <;> rcases hw with rfl | rfl <;>
        simp [link, turn, PairAt, ha.flip, ha.symm.flip, ht.flip, ht.symm.flip,
          e, e.symm, ed, ed.symm, Equiv.swap_apply_def]
    · have hu : w ≠ u := fun h => hw (.inl h)
      have hv : w ≠ v := fun h => hw (.inr h)
      simp [link, turn, PairAt, hw, hu, hv, Equiv.swap_apply_def]
  · have h₁ : s ≠ a := fun h => hs (.inl h)
    have h₂ : s ≠ d := fun h => hs (.inr h)
    by_cases hu : w = u
    · simp [link, turn, ha.invariant, hu, hs, h₁, h₂, Equiv.swap_apply_def]
    · simp [link, turn, ha.invariant, hu, hs, h₁, h₂, Equiv.swap_apply_def]

theorem doubleCell_exact {a d : Addr m b} {i : AddrCoord m b}
    (ha : Along i (addrBits a) (addrBits d))
    {u v : Tag k l q} {t : TagCoord k l q} (ht : Along t (tagBits u) (tagBits v))
    {p e : Gates (Wire m b k l q)}
    (hp : Cell p (addrWire i) borrowed (controls (fun _ => False) (fun _ => True)) (turnTest (tagBits u)))
    (he : Cell e (tagWire t) borrowed (controls (· ≠ i) (· ≠ t))
      (linkTest (addrBits a) (addrBits d) (tagBits u) (tagBits v)))
    (s : Bits (Wire m b k l q)) :
    observe (run (((p ++ e) ++ p) ++ e) s) =
      (Equiv.swap (a, u) (d, u) * Equiv.swap (a, v) (d, v) : Equiv.Perm (Point m b k l q)) (observe s) := by
  classical
  have hturn (x : Bits (Wire m b k l q)) :
      flatten (observe (run p x)) = turn i (tagBits u) (flatten (observe x)) := by
    simp [hp.exactRun, turn, turnTest]
  have hlink (x : Bits (Wire m b k l q)) :
      flatten (observe (run e x)) =
        link t (addrBits a) (addrBits d) (tagBits u) (tagBits v) (flatten (observe x)) := by
    simp [he.exactRun, link, linkTest]
  apply flatten.injective
  simp only [run_append, hturn, hlink, double_action ha ht]
  simp only [Equiv.Perm.mul_apply, flatten_swap]
  rfl

end Sweep

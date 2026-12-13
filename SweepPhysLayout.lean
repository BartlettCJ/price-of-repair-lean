import SweepBase
import Memory
import Cells
import Mathlib.Data.Fintype.Sum

/-! The flags are the resettable summand. Every other wire persists,
including the arbitrary borrowed bit used by the signed toggles. -/
namespace Sweep

open Repair RepairPacking

abbrev AddrCoord (m b : ℕ) := Fin m ⊕ Fin b
abbrev TagCoord (k l q : ℕ) := Fin k ⊕ (Fin l ⊕ Fin q)
abbrev Retained (m k l q : ℕ) := (Fin m ⊕ TagCoord k l q) ⊕ Unit
abbrev Wire (m b k l q : ℕ) := Retained m k l q ⊕ Fin b

variable {m b k l q : ℕ}

def addrBits (a : Addr m b) : Bits (AddrCoord m b) := Sum.elim a.1 a.2
def tagBits (a : Tag k l q) : Bits (TagCoord k l q) := Sum.elim a.1 (Sum.elim a.2.1 a.2.2)
def bitsAddr (a : Bits (AddrCoord m b)) : Addr m b := (a ∘ Sum.inl, a ∘ Sum.inr)
def bitsTag (a : Bits (TagCoord k l q)) : Tag k l q :=
  (a ∘ Sum.inl, a ∘ Sum.inr ∘ Sum.inl, a ∘ Sum.inr ∘ Sum.inr)

@[simp] theorem addrBits_bitsAddr (a : Bits (AddrCoord m b)) : addrBits (bitsAddr a) = a := by
  funext j; cases j <;> rfl

@[simp] theorem tagBits_bitsTag (a : Bits (TagCoord k l q)) : tagBits (bitsTag a) = a := by
  funext j; rcases j with _ | (_ | _) <;> rfl

@[simp] theorem bitsAddr_addrBits (a : Addr m b) : bitsAddr (addrBits a) = a := rfl
@[simp] theorem bitsTag_tagBits (a : Tag k l q) : bitsTag (tagBits a) = a := rfl

def addrWire : AddrCoord m b → Wire m b k l q
  | .inl i => .inl (.inl (.inl i))
  | .inr i => .inr i

def tagWire (i : TagCoord k l q) : Wire m b k l q := .inl (.inl (.inr i))
def borrowed : Wire m b k l q := .inl (.inr ())

@[simp] theorem addrWire_eq (i j : AddrCoord m b) :
    addrWire (k := k) (l := l) (q := q) i = addrWire j ↔ i = j := by
  cases i <;> cases j <;> simp [addrWire]

@[simp] theorem tagWire_eq (i j : TagCoord k l q) :
    tagWire (m := m) (b := b) i = tagWire j ↔ i = j := by simp [tagWire]

@[simp] theorem addrWire_ne_tagWire (i : AddrCoord m b) (j : TagCoord k l q) :
    addrWire i ≠ tagWire j := by cases i <;> simp [addrWire, tagWire]

@[simp] theorem tagWire_ne_addrWire (i : TagCoord k l q) (j : AddrCoord m b) :
    tagWire i ≠ addrWire j := (addrWire_ne_tagWire j i).symm

@[simp] theorem addrWire_ne_borrowed (i : AddrCoord m b) :
    addrWire (k := k) (l := l) (q := q) i ≠ borrowed := by
  cases i <;> simp [addrWire, borrowed]

@[simp] theorem tagWire_ne_borrowed (i : TagCoord k l q) :
    tagWire (m := m) (b := b) i ≠ borrowed := by simp [tagWire, borrowed]

def addrOf (x : Bits (Wire m b k l q)) : Bits (AddrCoord m b) := x ∘ addrWire
def tagOf (x : Bits (Wire m b k l q)) : Bits (TagCoord k l q) := x ∘ tagWire

def observe (x : Bits (Wire m b k l q)) : Point m b k l q :=
  (bitsAddr (addrOf x), bitsTag (tagOf x))

def liftBits (a : Bits (AddrCoord m b)) (t : Bits (TagCoord k l q)) (d : Bool) :
    Bits (Wire m b k l q)
  | .inl (.inl (.inl i)) => a (.inl i)
  | .inl (.inl (.inr i)) => t i
  | .inl (.inr ()) => d
  | .inr i => a (.inr i)

def liftPoint (x : Point m b k l q) (d : Bool) : Bits (Wire m b k l q) :=
  liftBits (addrBits x.1) (tagBits x.2) d

@[simp] theorem addrOf_liftBits (a : Bits (AddrCoord m b)) (t : Bits (TagCoord k l q)) (d : Bool) :
    addrOf (liftBits a t d) = a := by funext i; cases i <;> rfl

@[simp] theorem tagOf_liftBits (a : Bits (AddrCoord m b)) (t : Bits (TagCoord k l q)) (d : Bool) :
    tagOf (liftBits a t d) = t := rfl

@[simp] theorem observe_liftPoint (x : Point m b k l q) (d : Bool) :
    observe (liftPoint x d) = x := by simp [observe, liftPoint]

@[simp] theorem addrBits_observe (x : Bits (Wire m b k l q)) :
    addrBits (observe x).1 = addrOf x := addrBits_bitsAddr _

@[simp] theorem tagBits_observe (x : Bits (Wire m b k l q)) :
    tagBits (observe x).2 = tagOf x := tagBits_bitsTag _

@[simp] theorem liftBits_addrWire (a : Bits (AddrCoord m b)) (t : Bits (TagCoord k l q)) (d : Bool)
    (i : AddrCoord m b) : liftBits a t d (addrWire i) = a i := by cases i <;> rfl

@[simp] theorem liftBits_tagWire (a : Bits (AddrCoord m b)) (t : Bits (TagCoord k l q)) (d : Bool)
    (i : TagCoord k l q) : liftBits a t d (tagWire i) = t i := rfl

@[simp] theorem addrOf_toggle_addr (t : AddrCoord m b) (e : Bool) (s : Bits (Wire m b k l q)) :
    addrOf (toggle (addrWire t) e s) = toggle t e (addrOf s) := by
  funext i; simp [addrOf, toggle]

@[simp] theorem addrOf_toggle_tag (t : TagCoord k l q) (e : Bool) (s : Bits (Wire m b k l q)) :
    addrOf (toggle (tagWire t) e s) = addrOf s := by funext i; simp [addrOf, toggle]

@[simp] theorem tagOf_toggle_addr (t : AddrCoord m b) (e : Bool) (s : Bits (Wire m b k l q)) :
    tagOf (toggle (addrWire t) e s) = tagOf s := by funext i; simp [tagOf, toggle]

@[simp] theorem tagOf_toggle_tag (t : TagCoord k l q) (e : Bool) (s : Bits (Wire m b k l q)) :
    tagOf (toggle (tagWire t) e s) = toggle t e (tagOf s) := by
  funext i; simp [tagOf, toggle]

theorem observe_eq {x y : Bits (Wire m b k l q)}
    (ha : addrOf x = addrOf y) (ht : tagOf x = tagOf y) : observe x = observe y := by
  simp [observe, ha, ht]

/-- A clean trace realizes the permutation. Every nonempty hit list
has a walk from the input, with one step for each hit. -/
def Implements (c : ℕ) (π : Equiv.Perm (Point m b k l q)) : Prop :=
  ∃ p : Gates (Wire m b k l q), ∀ {x y hits}, Trace p x hits y →
    (hits = [] ∧ observe y = π (observe x)) ∨
      (0 < hits.length ∧ FaultLayers.Walk (H c) hits.length (observe x) (observe y))

def complementV (u : Point m b k l q) : Point m b k l q :=
  (u.1, (fun i => !u.2.1 i), u.2.2)

def complementGates (m b k l q : ℕ) : Gates (Wire m b k l q) :=
  (List.finRange k).map fun i => flipGate (tagWire (.inl i))

/-- Turn the end-to-end coordinate guarantee into a fixed storage circuit.
The retained support places no conditions on the borrowed wire or on y,z. -/
theorem stores_of_sweep {M : Type} {r lower upper : ℕ}
    (S : M → Set (Word m))
    (p : Gates (Wire m b k l q)) (hne : ∀ i, (S i).Nonempty)
    (hsep : Pairwise fun i j => Disjoint (S i) (S j))
    (hw : ∃ v : Word k, lower ≤ RepairMulti.weight v ∧ RepairMulti.weight v ≤ upper)
    (hclose : ∀ i {x y hits}, Trace p x hits y → hits.length ≤ r →
      (observe x).1.1 ∈ S i → (observe x).1.2 = zero →
      lower ≤ RepairMulti.weight (observe x).2.1 →
      RepairMulti.weight (observe x).2.1 ≤ upper →
      (observe y).1.1 ∈ S i ∧ lower ≤ RepairMulti.weight (observe y).2.1 ∧
        RepairMulti.weight (observe y).2.1 ≤ upper) :
    Stores (Retained m k l q) (Fin b) M r (fun _ => p) := by
  let support (i : M) : Set (Bits (Retained m k l q)) :=
    {x | (observe (start (F := Fin b) x)).1.1 ∈ S i ∧
      lower ≤ RepairMulti.weight (observe (start (F := Fin b) x)).2.1 ∧
      RepairMulti.weight (observe (start (F := Fin b) x)).2.1 ≤ upper}
  have hd (x : Bits (Wire m b k l q)) :
      (observe (start (F := Fin b) (retain x))).1.1 = (observe x).1.1 := rfl
  have hv (x : Bits (Wire m b k l q)) :
      (observe (start (F := Fin b) (retain x))).2.1 = (observe x).2.1 := rfl
  apply Stores.ofFixed support
  · intro i
    obtain ⟨a, ha⟩ := hne i
    obtain ⟨v, hl, hu⟩ := hw
    let x : Bits (Wire m b k l q) := liftPoint ((a, zero), v, zero, zero) false
    refine ⟨retain x, ?_⟩
    change ((observe (start (retain x))).1.1 ∈ S i ∧ _)
    rw [hd, hv, observe_liftPoint]
    exact ⟨ha, hl, hu⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hsep hij) hx.1 hy.1
  · intro i x hx hits y hlen tr
    change (observe (start (retain y))).1.1 ∈ S i ∧ _
    rw [hd, hv]
    exact hclose i tr hlen hx.1 rfl hx.2.1 hx.2.2

end Sweep

import MultiRouteCube
import FaultLayers

namespace Sweep
open RepairPacking RepairMulti RepairCircuits

abbrev Addr (m b : ℕ) := Word m × Word b
abbrev Tag (k l q : ℕ) := Word k × Word l × Word q
abbrev Point (m b k l q : ℕ) := Addr m b × Tag k l q

variable {m b k l q : ℕ}

def addrDist (x y : Addr m b) : ℕ := dist x.1 y.1 + dist x.2 y.2

def TagEdge (x y : Tag k l q) : Prop :=
  ProductEdge CubeEdge (ProductEdge CubeEdge CubeEdge) x y

structure H (c : ℕ) (x y : Point m b k l q) : Prop where
  vl : weight x.2.1 ≤ weight y.2.1 + 2
  vr : weight y.2.1 ≤ weight x.2.1 + 2
  yl : weight x.2.2.1 ≤ weight y.2.2.1 + 2
  yr : weight y.2.2.1 ≤ weight x.2.2.1 + 2
  ad : addrDist x.1 y.1 ≤ 1 ∨
    (weight x.2.1 = c ∧ weight y.2.1 = c ∧ addrDist x.1 y.1 ≤ 2)

structure Data (m b : ℕ) where
  S : Set (Word m)
  I : ℕ → Set (Addr m b)
  F : ℕ → Set (Addr m b)
  G : ℕ → Set (Addr m b)

structure Data.Valid (a : Data m b) (r : ℕ) : Prop where
  nonempty : a.S.Nonempty
  initial : ∀ x ∈ a.S, (x, zero) ∈ a.I 0
  final : ∀ x ∈ a.F r, x.1 ∈ a.S
  subI : ∀ j ≤ r, a.I j ⊆ a.G j
  subF : ∀ j ≤ r, a.F j ⊆ a.G j
  stepI : ∀ j < r, ∀ x ∈ a.I j, ∀ y, addrDist x y ≤ 1 → y ∈ a.I (j+1)
  stepF : ∀ j < r, ∀ x ∈ a.F j, ∀ y, addrDist x y ≤ 1 → y ∈ a.F (j+1)
  stepG : ∀ j < r, ∀ x ∈ a.G j, ∀ y, addrDist x y ≤ 2 → y ∈ a.G (j+1)
  conn : ∀ j ≤ r, ∀ x ∈ a.G j, ∀ y ∈ a.G j, Relation.ReflTransGen
    (fun u v => u ∈ a.G j ∧ v ∈ a.G j ∧ addrDist u v = 1) x y

def A (r j : ℕ) := 8 * (r+1-j)
def B (r j : ℕ) := A r 0 + 8*(j+1)
def E (r : ℕ) := B r r + 8*r + 10
def D (r : ℕ) := 2*E r + A r 0 + 10
def J (r : ℕ) := D r + 2*B r r + 1
def T (r q : ℕ) := 2^q * D r
def special (l j : ℕ) : Set (Word l) := {y | weight y < 8*j}

structure Sizes (r k l q lo hi : ℕ) : Prop where
  big : 10*T r q ≤ k
  even : k % 2 = 0
  groups : 1 ≤ q
  lanes : 8*r+12 ≤ l
  bounds : ∀ w : ℕ, k/2 ≤ w+3*T r q → w ≤ k/2+3*T r q →
    lo ≤ k.choose w ∧ k.choose w ≤ hi

structure Data.Room (a : Data m b) (r k l q lo hi : ℕ) : Prop where
  move : ∀ j ≤ r, hi * (2^l * 2^q * (a.I j).ncard +
    (special l j).ncard * 2^q * (a.G j).ncard) ≤
    lo * (2^l - (special l j).ncard) * (2^q-1) * (a.F j).ncard
  close : ∀ j ≤ r, hi * J r * (special l j).ncard * 2^q * (a.G j).ncard ≤
    lo * (2^l - (special l j).ncard) * 2^q * (a.F j).ncard

end Sweep

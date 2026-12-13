import Gates
import Mathlib.Data.Set.Lattice

namespace Repair

variable {D F M : Type} [DecidableEq D] [DecidableEq F]

/-- Reset every flag to zero while preserving the retained word. -/
def start (x : Bits D) : Bits (D ⊕ F) := Sum.elim x (fun _ => false)

/-- Read the retained word just before (or just after) the next reset. -/
def retain (y : Bits (D ⊕ F)) : Bits D := fun i => y (.inl i)

/-- At each boundary every message has a nonempty support, and supports are
disjoint. Each support contains all its message's successors for the round. -/
def Stores (D F M : Type) [DecidableEq D] [DecidableEq F] (r : ℕ)
    (p : ℕ → Gates (D ⊕ F)) : Prop :=
  ∃ S : ℕ → M → Set (Bits D),
    (∀ n m, (S n m).Nonempty) ∧
    (∀ n, Pairwise fun m m' => Disjoint (S n m) (S n m')) ∧
    ∀ n m x, x ∈ S n m → ∀ l y, l.length ≤ r → Trace (p n) (start x) l y →
      retain y ∈ S (n+1) m

/-- A fixed circuit with fixed supports is an indefinite storage scheme. -/
theorem Stores.ofFixed {r : ℕ} {p : Gates (D ⊕ F)} (S : M → Set (Bits D))
    (hne : ∀ m, (S m).Nonempty) (hdisj : Pairwise fun m m' => Disjoint (S m) (S m'))
    (hclose : ∀ m x, x ∈ S m → ∀ l y, l.length ≤ r → Trace p (start x) l y → retain y ∈ S m) :
    Stores D F M r (fun _ => p) :=
  ⟨fun _ => S, fun _ => hne, fun _ => hdisj, fun _ => hclose⟩

end Repair

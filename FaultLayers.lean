import Std

/-
  Abstract composition lemma for faults at arbitrary cuts.
  X forgets the arbitrary borrowed bits. A label is the least fault budget
  admitting a state. Large labels may be truncated to the budget plus one.
-/

namespace FaultLayers

variable {X : Type} {H : X → X → Prop}

inductive Walk (H : X → X → Prop) : Nat → X → X → Prop
  | nil (x : X) : Walk H 0 x x
  | step {n : Nat} {x y z : X} : Walk H n x y → H y z → Walk H (n+1) x z

def Graded (H : X → X → Prop) (u : X → Nat) : Prop :=
  ∀ x y, H x y → u y ≤ u x + 1

theorem walk_bound {u : X → Nat} (hu : Graded H u) {n : Nat} {x y : X}
    (w : Walk H n x y) : u y ≤ u x + n := by
  induction w with
  | nil => simp
  | @step n x y z _ e ih =>
    have := hu y z e
    omega

/- Only membership at level j can change during one stage. -/
def OneLevel (j : Nat) (u v : X → Nat) : Prop :=
  ∀ x k, k ≠ j → (u x ≤ k ↔ v x ≤ k)

theorem across {j : Nat} {u v : X → Nat} (hu : Graded H u)
    (hv : Graded H v) (hd : OneLevel j u v) :
    ∀ x y, H x y → v y ≤ u x + 1 := by
  intro x y e
  by_cases h : u x + 1 = j
  · have h' : u x ≠ j := by omega
    have hi := (hd x (u x) h').mp (Nat.le_refl _)
    have := hv x y e
    omega
  · exact (hd y (u x + 1) h).mp (hu x y e)

structure Macro (H : X → X → Prop) (u v : X → Nat) where
  ideal : X → X
  level : Nat
  before : Graded H u
  after : Graded H v
  change : OneLevel level u v
  exact_image : ∀ x, v (ideal x) ≤ u x

/- The two alternatives are deliberately different. An inactive flag may
   take all the hits, leaving the rest of an operation ideal. -/
def Hit {u v : X → Nat} (m : Macro H u v) (q : Nat) (x y : X) : Prop :=
  Walk H q (m.ideal x) y ∨ (0 < q ∧ Walk H q x y)

theorem charge {u v : X → Nat} (m : Macro H u v) {q : Nat} {x y : X}
    (e : Hit m q x y) : v y ≤ u x + q := by
  rcases e with e | ⟨pos, w⟩
  · have := walk_bound m.after e
    have := m.exact_image x
    omega
  · cases w with
    | nil => omega
    | @step n a z b w' h =>
      have := walk_bound m.before w'
      have := across m.before m.after m.change _ _ h
      omega

inductive Run (H : X → X → Prop) :
    (X → Nat) → (X → Nat) → Nat → X → X → Prop
  | start (u : X → Nat) (x : X) : Run H u u 0 x x
  | append {u v w : X → Nat} {n q : Nat} {x y z : X}
      (prev : Run H u v n x y) (m : Macro H v w) (hits : Hit m q y z) :
      Run H u w (n+q) x z
  | enlarge {u v w : X → Nat} {n : Nat} {x y : X}
      (prev : Run H u v n x y) (weaken : ∀ a, w a ≤ v a) :
      Run H u w n x y

theorem all_cuts {u v : X → Nat} {n : Nat} {x y : X}
    (run : Run H u v n x y) : v y ≤ u x + n := by
  induction run with
  | start => simp
  | append _ m e ih =>
    have := charge m e
    omega
  | enlarge _ h ih => exact Nat.le_trans (h _) ih

theorem interval {u v : X → Nat} {n r : Nat} {x y : X}
    (run : Run H u v n x y) (init : u x = 0) (budget : n ≤ r)
    (legal : X → Prop) (final : ∀ a, v a ≤ r → legal a) : legal y := by
  apply final
  have := all_cuts run
  omega

#print axioms all_cuts
#print axioms interval

end FaultLayers

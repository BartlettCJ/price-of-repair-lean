import RouteProof
import Memory
import Mathlib.Data.Fintype.Sum

namespace Repair
open RepairCircuits Layout
variable {A K X : Type}

def extra (e : Bits A ≃ X) : Bits (Option A) ≃ X × Bool where
  toFun s := (e (fun i => s (some i)), s none)
  invFun x j := match j with
    | none => x.2
    | some i => e.symm x.1 i
  left_inv s := by funext j; cases j <;> simp
  right_inv x := by simp

theorem extra_step {e : Bits A ≃ X} {R : X → X → Prop} (he : Respects R e) :
    Respects (ProductEdge R Ne) (extra e) := by
  intro x y
  let u := fun j => x (some j)
  let v := fun j => y (some j)
  change CubeEdge x y ↔ (R (e u) (e v) ∧ x none = y none) ∨
    (e u = e v ∧ x none ≠ y none)
  rw [← he,e.injective.eq_iff]
  constructor
  · rintro ⟨_ | i,h,k⟩
    · exact .inr ⟨funext fun j => k (some j) (by simp),h⟩
    · exact .inl ⟨⟨i,h,fun j hj => k (some j) (by simp [hj])⟩,k none (by simp)⟩
  · rintro (⟨⟨i,h,k⟩,t⟩ | ⟨a,b⟩)
    · refine ⟨some i,h,?_⟩
      rintro (_|j) hj
      · exact t
      · exact k j (fun e => hj (congrArg some e))
    · refine ⟨none,b,?_⟩
      rintro (_|j) hj
      · contradiction
      · exact congrFun a j

abbrev Retained (A K : Type) := A ⊕ (Option K ⊕ Unit)
abbrev Register (A K : Type) := Retained A K ⊕ Bool
abbrev guardWire : Register A K := .inr true
abbrev dataWire (i : A) : Register A K := .inl (.inl i)
abbrev tagWire (j : Option K) : Register A K := .inl (.inr (.inl j))
abbrev tempWire : Register A K := .inl (.inr (.inr ()))

def firstWires : Layout (Register A K) (Option A) K where
  map
    | .inl none => .inr false
    | .inl (some i) => dataWire i
    | .inr j => tagWire j
  dirty := tempWire
  inj := by
    rintro ((_ | i)|j) ((_ | k)|l) h <;> simp_all [dataWire,tagWire]
  fresh := by rintro ((_ | i)|j) <;> simp [tempWire,dataWire,tagWire]

def secondWires : Layout (Register A K) (Option (Option A)) K where
  map
    | .inl none => guardWire
    | .inl (some none) => .inr false
    | .inl (some (some i)) => dataWire i
    | .inr j => tagWire j
  dirty := tempWire
  inj := by
    rintro ((_ | (_ | i))|j) ((_ | (_ | k))|l) h <;> simp_all [dataWire,tagWire,guardWire]
  fresh := by rintro ((_ | (_ | i))|j) <;> simp [tempWire,dataWire,tagWire,guardWire]

theorem guardOutside : (firstWires (A := A) (K := K)).outside guardWire := by
  refine ⟨by simp [firstWires,guardWire,tempWire],?_⟩
  rintro ((_ | i)|j) <;> simp [firstWires,guardWire,dataWire,tagWire]

def extract (e : Bits A ≃ X) (x : Bits (Retained A K)) := e (fun i => x (.inl i))

theorem read_first (e : Bits A ≃ X) (x : Bits (Register A K)) :
    firstWires.view (extra e) x =
      ((extract e (retain x), x (.inr false)), fun j => x (tagWire j)) := rfl

theorem read_second (e : Bits A ≃ X) (x : Bits (Register A K)) :
    secondWires.view (extra (extra e)) x =
      (((extract e (retain x), x (.inr false)), x guardWire), fun j => x (tagWire j)) := rfl

theorem guard_agree [DecidableEq A] [DecidableEq K]
    {p : Gates (Register A K)} {x y : Bits (Register A K)} (e : Bits A ≃ X)
    (hq : firstWires.quiet p) (tr : Trace p x [guardWire] y) :
    firstWires.view (extra e) y = firstWires.view (extra e) (run p x) := by
  have h := hq _ guardOutside
  have eq (j) := tr.agree h.1 (j := j)
  rw [read_first,read_first]
  have ha : (fun i : A => y (dataWire i)) = (fun i => run p x (dataWire i)) :=
    funext fun i => eq _ (by simp [dataWire,guardWire])
  have hw : (fun j : Option K => y (tagWire j)) = (fun j => run p x (tagWire j)) :=
    funext fun j => eq _ (by simp [tagWire,guardWire])
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg e ha)
    (eq (.inr false) (by simp [guardWire]))) hw

end Repair

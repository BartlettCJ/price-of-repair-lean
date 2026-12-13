import MultiRouteSets
import FaultLayers

namespace RepairMulti

open Repair RepairPacking

abbrev Retained (m l : ℕ) := (Fin m ⊕ Fin l) ⊕ Unit
abbrev Wire (m l b : ℕ) := Retained m l ⊕ Fin b

variable {m l b : ℕ}

def dataWire (i : Fin m) : Wire m l b := .inl (.inl (.inl i))
def tagWire (i : Fin l) : Wire m l b := .inl (.inl (.inr i))
def flagWire (i : Fin b) : Wire m l b := .inr i
def borrowed : Wire m l b := .inl (.inr ())

def isFlag : Wire m l b → Bool
  | .inl _ => false
  | .inr _ => true

/-- Read the regular address and the flags, leaving out the arbitrary borrowed bit. -/
def observe (x : Bits (Wire m l b)) : Point m l b :=
  ((fun i => x (dataWire i), fun i => x (tagWire i)), fun i => x (flagWire i))

def liftPoint (z : Point m l b) (d : Bool) : Bits (Wire m l b) :=
  Sum.elim (Sum.elim (Sum.elim z.1.1 z.1.2) (fun _ => d)) z.2

@[simp] theorem observe_liftPoint (z : Point m l b) (d : Bool) : observe (liftPoint z d) = z := rfl

theorem observe_congr {x y : Bits (Wire m l b)}
    (h : ∀ j, j ≠ borrowed → x j = y j) : observe x = observe y := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      exact h _ (by simp [dataWire, borrowed])
    · funext i
      exact h _ (by simp [tagWire, borrowed])
  · funext i
    exact h _ (by simp [flagWire, borrowed])

theorem congr_of_observe_eq {x y : Bits (Wire m l b)} (h : observe x = observe y)
    {j : Wire m l b} (hj : j ≠ borrowed) : x j = y j := by
  rcases j with ((i | i) | u) | i
  · exact congrFun (congrArg (fun z : Point m l b => z.1.1) h) i
  · exact congrFun (congrArg (fun z : Point m l b => z.1.2) h) i
  · cases u
    exact (hj rfl).elim
  · exact congrFun (congrArg (fun z : Point m l b => z.2) h) i

private theorem dist_at_most_one {d : ℕ} {x y : RepairPacking.Word d} (i : Fin d)
    (h : ∀ j, j ≠ i → x j = y j) : dist x y ≤ 1 := by
  by_cases he : x i = y i
  · have heq : x = y := funext fun j => by
      by_cases hj : j = i
      · subst j; exact he
      · exact h j hj
    simp [heq]
  · exact le_of_eq (dist_eq_one.mpr ⟨i, he, h⟩)

private theorem one_bounds {x y : Bits (Wire m l b)} {i : Wire m l b}
    (h : ∀ j, j ≠ borrowed → j ≠ i → x j = y j) :
    dist (observe x).1.1 (observe y).1.1 + dist (observe x).1.2 (observe y).1.2 +
      dist (observe x).2 (observe y).2 ≤ 1 ∧
    dist (observe x).2 (observe y).2 ≤ if isFlag i then 1 else 0 := by
  rcases i with ((i | i) | u) | i
  · have hd : dist (observe x).1.1 (observe y).1.1 ≤ 1 :=
      dist_at_most_one i fun j hj => h _ (by simp [dataWire, borrowed]) (by simpa [dataWire] using hj)
    have ht : (observe x).1.2 = (observe y).1.2 :=
      funext fun j => h _ (by simp [tagWire, borrowed]) (by simp [tagWire])
    have hf : (observe x).2 = (observe y).2 :=
      funext fun j => h _ (by simp [flagWire, borrowed]) (by simp [flagWire])
    simp [ht, hf, hd]
  · have ht : dist (observe x).1.2 (observe y).1.2 ≤ 1 :=
      dist_at_most_one i fun j hj => h _ (by simp [tagWire, borrowed]) (by simpa [tagWire] using hj)
    have hd : (observe x).1.1 = (observe y).1.1 :=
      funext fun j => h _ (by simp [dataWire, borrowed]) (by simp [dataWire])
    have hf : (observe x).2 = (observe y).2 :=
      funext fun j => h _ (by simp [flagWire, borrowed]) (by simp [flagWire])
    simp [hd, hf, ht]
  · cases u
    have he : observe x = observe y := observe_congr fun j hj => h j hj hj
    simp [he]
  · have hf : dist (observe x).2 (observe y).2 ≤ 1 :=
      dist_at_most_one i fun j hj => h _ (by simp [flagWire, borrowed]) (by simpa [flagWire] using hj)
    have hd : (observe x).1.1 = (observe y).1.1 :=
      funext fun j => h _ (by simp [dataWire, borrowed]) (by simp [dataWire])
    have ht : (observe x).1.2 = (observe y).1.2 :=
      funext fun j => h _ (by simp [tagWire, borrowed]) (by simp [tagWire])
    simp [hd, ht, hf, isFlag]

private theorem one_step {x y : Bits (Wire m l b)} {i : Wire m l b}
    (h : ∀ j, j ≠ borrowed → j ≠ i → x j = y j) : H (observe x) (observe y) := by
  have hb := one_bounds h
  unfold H
  refine ⟨hb.1.trans (by decide), hb.2.trans ?_⟩
  split <;> decide

/-- Two updates can share a step unless they affect distinct flags. -/
def CanPair (i j : Wire m l b) : Prop := i = j ∨ isFlag i = false ∨ isFlag j = false

private theorem two_step {x y : Bits (Wire m l b)} {i j : Wire m l b} (hp : CanPair i j)
    (h : ∀ k, k ≠ borrowed → k ≠ i → k ≠ j → x k = y k) : H (observe x) (observe y) := by
  rcases hp with hij | hf
  · subst j
    exact one_step fun k hk hi => h k hk hi hi
  let z : Bits (Wire m l b) := fun k => if k = i then x k else y k
  have h₁ : ∀ k, k ≠ borrowed → k ≠ j → x k = z k := by
    intro k hk hj
    by_cases hi : k = i
    · simp [z, hi]
    · simp [z, hi, h k hk hi hj]
  have h₂ : ∀ k, k ≠ borrowed → k ≠ i → z k = y k := by
    intro k _ hi
    simp [z, hi]
  have e₁ := one_bounds h₁
  have e₂ := one_bounds h₂
  have hd := dist_triangle (observe x).1.1 (observe z).1.1 (observe y).1.1
  have ht := dist_triangle (observe x).1.2 (observe z).1.2 (observe y).1.2
  have hfl := dist_triangle (observe x).2 (observe z).2 (observe y).2
  unfold H
  refine ⟨by omega, ?_⟩
  rcases hf with hi | hj
  · simp only [hi, Bool.false_eq_true, if_false] at e₂
    cases hflag : isFlag j <;> simp [hflag] at e₁ <;> omega
  · simp only [hj, Bool.false_eq_true, if_false] at e₁
    cases hflag : isFlag i <;> simp [hflag] at e₂ <;> omega

/-- One step per hit is sufficient when all differing visible coordinates
belong to the hit list. Repetition and hits on the borrowed wire are allowed. -/
theorem walk_on_hits {hits : List (Wire m l b)} {x y : Bits (Wire m l b)}
    (h : ∀ j, j ≠ borrowed → j ∉ hits → x j = y j) :
    FaultLayers.Walk H hits.length (observe x) (observe y) := by
  induction hits generalizing y with
  | nil =>
    have he := observe_congr fun j hj => h j hj (by simp)
    rw [← he]
    exact .nil _
  | cons i hits ih =>
    let z : Bits (Wire m l b) := fun j => if j = i then x j else y j
    have hz : ∀ j, j ≠ borrowed → j ∉ hits → x j = z j := by
      intro j hj hl
      by_cases e : j = i
      · simp [z, e]
      · simp [z, e, h j hj (by simp [e, hl])]
    exact .step (ih hz) (one_step (i := i) (by intro j _ hj; simp [z, hj]))

/-- The one exceptional target change can be charged to any compatible hit. -/
theorem walk_with_target {hits : List (Wire m l b)} {i : Wire m l b} {x y : Bits (Wire m l b)}
    (hPair : ∃ j ∈ hits, CanPair i j)
    (h : ∀ j, j ≠ borrowed → j ≠ i → j ∉ hits → x j = y j) :
    FaultLayers.Walk H hits.length (observe x) (observe y) := by
  classical
  induction hits generalizing y with
  | nil => simp at hPair
  | cons j hits ih =>
    by_cases hj : CanPair i j
    · let z : Bits (Wire m l b) := fun k => if k = i ∨ k = j then x k else y k
      have hz : ∀ k, k ≠ borrowed → k ∉ hits → x k = z k := by
        intro k hk hl
        by_cases e : k = i ∨ k = j
        · simp [z, e]
        · obtain ⟨hi, hj'⟩ := not_or.mp e
          simp [z, e, h k hk hi (by simp [hj', hl])]
      exact .step (walk_on_hits hz) (two_step hj (by intro k _ hi hj'; simp [z, hi, hj']))
    · obtain ⟨k, hk, hp⟩ := hPair
      have hk' : k ∈ hits := (List.mem_cons.mp hk).resolve_left (fun e => hj (e ▸ hp))
      let z : Bits (Wire m l b) := fun k => if k = j then x k else y k
      have hz : ∀ k, k ≠ borrowed → k ≠ i → k ∉ hits → x k = z k := by
        intro k hk hi hl
        by_cases e : k = j
        · simp [z, e]
        · simp [z, e, h k hk hi (by simp [e, hl])]
      exact .step (ih ⟨k, hk', hp⟩ hz) (one_step (i := j) (by intro k _ hj'; simp [z, hj']))

end RepairMulti

import Layout
import TagRouting

namespace Repair
open RepairCircuits Equiv
variable {I A K : Type} [DecidableEq I] [DecidableEq A] [DecidableEq K]

def Along (t : I) (a b : Bits I) := a t ≠ b t ∧ ∀ j, j ≠ t → a j = b j

def PairAt (a b x : Bits I) := x = a ∨ x = b

omit [DecidableEq I] in
theorem Along.pair {t : I} {a b : Bits I} (h : Along t a b) (x : Bits I) :
    PairAt a b x ↔ ∀ j, j ≠ t → x j = a j := by
  classical
  constructor
  · rintro (rfl | rfl) j hj
    · rfl
    · exact (h.2 j hj).symm
  · intro hh
    by_cases e : x t = a t
    · exact Or.inl (funext fun j => if ht : j = t then ht.symm ▸ e else hh j ht)
    · right
      funext j
      by_cases ht : j = t
      · subst j
        have hab := h.1
        cases ha : a t <;> cases hb : b t <;> cases hx : x t <;> simp_all
      · exact (hh j ht).trans (h.2 j ht)

theorem Along.flip {t : I} {a b : Bits I} (h : Along t a b) : toggle t true a = b := by
  funext j
  by_cases hj : j = t
  · subst j
    have he := h.1
    cases ha : a t <;> cases hb : b t <;> simp_all
  · exact (toggle_ne hj _ _).trans (h.2 _ hj)

omit [DecidableEq I] in
theorem Along.symm {t : I} {a b : Bits I} (h : Along t a b) : Along t b a :=
  ⟨Ne.symm h.1,fun j hj => (h.2 j hj).symm⟩

omit [DecidableEq I] in
theorem Along.ne {t : I} {a b : Bits I} (h : Along t a b) : a ≠ b :=
  fun e => h.1 (congrFun e _)

theorem Along.invariant {t : I} {a b : Bits I} (h : Along t a b) (x : Bits I) (v : Bool) :
    PairAt a b (toggle t v x) ↔ PairAt a b x := by
  rw [h.pair,h.pair]
  exact ⟨fun f j hj => by simpa [hj] using f j hj, fun f j hj => by simpa [hj] using f j hj⟩

@[simp] theorem toggle_off (t : I) (x : Bits I) : toggle t false x = x := by
  funext j; simp [toggle]
@[simp] theorem toggle_twice (t : I) (x : Bits I) : toggle t true (toggle t true x) = x := by
  funext j; by_cases h : j = t <;> simp [toggle,h]

abbrev Tags (K : Type) := Bits (Option K)
def vacant : Tags K := fun _ => false
def marked : Tags K := fun j => j.isNone

omit [DecidableEq K] in
theorem exceptionEdge : Along none (vacant : Tags K) marked := by
  constructor
  · simp [vacant,marked]
  · intro j hj; cases j <;> simp_all [vacant,marked]

def rare (w : Tags K) : Prop := PairAt vacant marked w

omit [DecidableEq K] in
theorem rare_iff (w : Tags K) : rare w ↔ ∀ j, j ≠ none → w j = false :=
  exceptionEdge.pair w

open Classical in
noncomputable def bit (p : Prop) : Bool := decide p
@[simp] theorem bit_iff {p : Prop} : bit p = true ↔ p := by
  classical
  simp [bit]
@[simp] theorem bit_true {p : Prop} (h : p) : bit p = true := bit_iff.mpr h
@[simp] theorem bit_false {p : Prop} (h : ¬p) : bit p = false := by
  simp [Bool.eq_false_iff,h]

abbrev Point (A K : Type) := Bits A × Tags K

noncomputable def turn (i : A) (z : Point A K) : Point A K :=
  (toggle i (bit (z.2 = vacant)) z.1,z.2)
noncomputable def link (a b : Bits A) (z : Point A K) : Point A K :=
  (z.1,toggle none (bit (PairAt a b z.1 ∧ rare z.2)) z.2)

theorem edge_action [DecidableEq (Bits A)] [DecidableEq (Tags K)]
    {a b : Bits A} {i : A} (h : Along i a b) (z : Point A K) :
    link a b (turn i (link a b (turn i z))) =
    (Equiv.swap (a,(vacant : Tags K)) (b,vacant) *
      Equiv.swap (a,marked) (b,marked) : Equiv.Perm (Point A K)) z := by
  obtain ⟨x,w⟩ := z
  have e : (vacant : Tags K) ≠ marked := exceptionEdge.ne
  have hab := h.ne
  have ht : toggle none true (vacant : Tags K) = marked := exceptionEdge.flip
  have hu : toggle none true (marked : Tags K) = vacant := exceptionEdge.symm.flip
  by_cases px : PairAt a b x
  · by_cases pw : rare w
    · rcases px with rfl|rfl <;> rcases pw with rfl|rfl <;>
        simp [link,turn,rare,PairAt,h.flip,h.symm.flip,ht,hu,e,e.symm,hab,hab.symm,Equiv.swap_apply_def]
    · have nv : w ≠ vacant := fun p => pw (.inl p)
      have nm : w ≠ marked := fun p => pw (.inr p)
      simp [link,turn,nv,nm,pw,Equiv.swap_apply_def]
  · have na : x ≠ a := fun p => px (.inl p)
    have nb : x ≠ b := fun p => px (.inr p)
    by_cases hv : w = vacant
    · simp [link,turn,hv,h.invariant,px,na,nb,Equiv.swap_apply_def]
    · simp [link,turn,hv,h.invariant,px,na,nb,Equiv.swap_apply_def]

end Repair

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! One exposed reset cannot keep two messages. The only attack used here is
a single optional flip at the start of each interval between joint resets.
The entire remaining ideal circuit may be an arbitrary time-dependent injection. -/

namespace Repair
open Finset
variable {ι : Type} [Fintype ι]

abbrev Word (ι : Type) := ι → Bool

def Near (x y : Word ι) : Prop :=
  ∃ i, ∀ j, j ≠ i → x j = y j

/-- Even a singleton dimension set is allowed, as is an empty register. -/
theorem escape (S : Finset (Word ι)) {x y : Word ι} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, Near u v := by
  classical
  by_contra h
  have closed : ∀ u ∈ S, ∀ v, Near u v → v ∈ S := by
    intro u hu v hv
    by_contra hn
    exact h ⟨u, hu, v, hn, hv⟩
  have reach : ∀ I : Finset ι, ∀ z : Word ι, (∀ j ∉ I, z j = x j) → z ∈ S := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro z hz
      have : z = x := funext fun j => hz j (by simp)
      exact this.symm ▸ hx
    | @insert i I hi ih =>
      intro z hz
      let w := fun j => if j = i then x j else z j
      have hw : w ∈ S := by
        apply ih
        intro j hj
        by_cases e : j = i
        · simp [w, e]
        · exact (if_neg e).trans (hz j (by simp [e, hj]))
      exact closed w hw z ⟨i, fun j e => if_neg e⟩
  exact hy (reach univ y (by simp))

/-- The fresh bit starts false. Either choice of that bit alone, or a
one-coordinate change of the retained word alone, is a legal attack. -/
def Step (P : Word ι × Bool → Word ι × Bool) (S T : Finset (Word ι)) : Prop :=
  ∀ x ∈ S, ∀ z : Word ι × Bool,
    (z.1 = x ∨ (z.2 = false ∧ Near x z.1)) → (P z).1 ∈ T

theorem growth {P : Word ι × Bool → Word ι × Bool} (hinj : Function.Injective P)
    {S T : Finset (Word ι)} (step : Step P S T) {x y : Word ι}
    (hx : x ∈ S) (hy : y ∉ S) : S.card < T.card := by
  classical
  obtain ⟨u, hu, v, hv, hn⟩ := escape S hx hy
  let A := S ×ˢ (univ : Finset Bool)
  have outside : (v, false) ∉ A := by simp [A, hv]
  have bound : (insert (v, false) A).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn P _ hinj.injOn
    intro z hz
    apply mem_product.mpr
    refine ⟨?_, mem_univ _⟩
    rcases mem_insert.mp hz with h | h
    · subst z
      exact step u hu (v, false) (Or.inr ⟨rfl, hn⟩)
    · exact step z.1 (mem_product.mp h).1 z (Or.inl rfl)
  rw [card_insert_of_not_mem outside] at bound
  simp [A] at bound
  omega

/-- The two disjoint support tubes can even be over-approximations.
Their first components are retained words just after each reset. -/
theorem no_one_reset
    (P : ℕ → Word ι × Bool → Word ι × Bool) (inj : ∀ t, Function.Injective (P t))
    (A B : ℕ → Finset (Word ι))
    (a0 : (A 0).Nonempty) (b0 : (B 0).Nonempty)
    (sa : ∀ t, Step (P t) (A t) (A (t+1)))
    (sb : ∀ t, Step (P t) (B t) (B (t+1)))
    (sep : ∀ t, Disjoint (A t) (B t)) : False := by
  classical
  have alive (S : ℕ → Finset (Word ι)) (start : (S 0).Nonempty)
      (s : ∀ t, Step (P t) (S t) (S (t+1))) : ∀ t, (S t).Nonempty := by
    intro t
    induction t with
    | zero => exact start
    | succ t ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨_, s t x hx (x, false) (Or.inl rfl)⟩
  have lower (t : ℕ) : t < (A t).card := by
    induction t with
    | zero => exact card_pos.mpr a0
    | succ t ih =>
      obtain ⟨x, hx⟩ := alive A a0 sa t
      obtain ⟨y, hy⟩ := alive B b0 sb t
      have out : y ∉ A t := fun h => disjoint_left.mp (sep t) h hy
      exact lt_of_le_of_lt ih (growth (inj t) (sa t) hx out)
  let N := Fintype.card (Word ι)
  exact (Nat.not_lt_of_le (card_le_univ (A N))) (lower N)

#print axioms no_one_reset
end Repair

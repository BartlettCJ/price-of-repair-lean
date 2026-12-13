import ResetLower

/- The full flag alphabet may be set at the initial cut. This holds for b ≤ r
   with b simultaneous reset bits and r ≥ 1 available flips. The other attack
   changes a single retained bit, leaving the flag vector at its reset value.
   The multiplier argument works for any finite flag alphabet. -/

namespace FlagLower
open Finset Repair
variable {ι α : Type} [Fintype ι] [Fintype α] (zero : α)

def Step (P : Word ι × α → Word ι × α) (S T : Finset (Word ι)) : Prop :=
  ∀ x ∈ S, ∀ z : Word ι × α,
    (z.1 = x ∨ (z.2 = zero ∧ Near x z.1)) → (P z).1 ∈ T

theorem growth {P : Word ι × α → Word ι × α} (hinj : Function.Injective P)
    {S T : Finset (Word ι)} (step : Step zero P S T) {x y : Word ι}
    (hx : x ∈ S) (hy : y ∉ S) : S.card < T.card := by
  classical
  obtain ⟨u, hu, v, hv, hn⟩ := escape S hx hy
  let A := S ×ˢ (univ : Finset α)
  have outside : (v, zero) ∉ A := by simp [A, hv]
  have bound : (insert (v, zero) A).card ≤ (T ×ˢ (univ : Finset α)).card := by
    apply card_le_card_of_injOn P _ hinj.injOn
    intro z hz
    apply mem_product.mpr
    refine ⟨?_, mem_univ _⟩
    rcases mem_insert.mp hz with h | h
    · subst z
      exact step u hu (v, zero) (Or.inr ⟨rfl, hn⟩)
    · exact step z.1 (mem_product.mp h).1 z (Or.inl rfl)
  rw [card_insert_of_not_mem outside] at bound
  rw [card_product, card_product] at bound
  by_contra! h
  exact Nat.not_succ_le_self _ (bound.trans (Nat.mul_le_mul_right _ h))

/-- The two disjoint support tubes can even be over-approximations.
Their first components are retained words just after each reset. -/
theorem no_full_flag_attack
    (P : ℕ → Word ι × α → Word ι × α) (inj : ∀ t, Function.Injective (P t))
    (A B : ℕ → Finset (Word ι))
    (a0 : (A 0).Nonempty) (b0 : (B 0).Nonempty)
    (sa : ∀ t, Step zero (P t) (A t) (A (t+1)))
    (sb : ∀ t, Step zero (P t) (B t) (B (t+1)))
    (sep : ∀ t, Disjoint (A t) (B t)) : False := by
  classical
  have alive (S : ℕ → Finset (Word ι)) (start : (S 0).Nonempty)
      (s : ∀ t, Step zero (P t) (S t) (S (t+1))) : ∀ t, (S t).Nonempty := by
    intro t
    induction t with
    | zero => exact start
    | succ t ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨_, s t x hx (x, zero) (Or.inl rfl)⟩
  have lower (t : ℕ) : t < (A t).card := by
    induction t with
    | zero => exact card_pos.mpr a0
    | succ t ih =>
      obtain ⟨x, hx⟩ := alive A a0 sa t
      obtain ⟨y, hy⟩ := alive B b0 sb t
      have out : y ∉ A t := fun h => disjoint_left.mp (sep t) h hy
      exact lt_of_le_of_lt ih (growth zero (inj t) (sa t) hx out)
  let N := Fintype.card (Word ι)
  exact (Nat.not_lt_of_le (card_le_univ (A N))) (lower N)

#print axioms no_full_flag_attack
end FlagLower

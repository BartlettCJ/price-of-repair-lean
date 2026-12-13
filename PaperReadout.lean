import Readout
import SweepExact

namespace Repair

variable {D F M : Type} [DecidableEq D] [DecidableEq F]

/-- A cut is specified by the number of gates already consumed. All histories
at the cut have the same prefix and may have used different numbers of hits. -/
def ReachesCut (p : ℕ → Gates (D ⊕ F)) (r : ℕ) (x : Bits D)
    (round cut : ℕ) (y : Bits (D ⊕ F)) : Prop :=
  ∃ u hits, Reach p r x round u ∧ hits.length ≤ r ∧
    Trace ((p round).take cut) (start u) hits y

/-- Proposition 10.1. A decoder at a cut is correct for every history
of the encoded message reaching that cut. -/
theorem readable_at_known_cut {r : ℕ} {p : ℕ → Gates (D ⊕ F)}
    (h : Readable D F M r p) :
    ∃ (encode : M → Bits D) (decode : ℕ → ℕ → Bits (D ⊕ F) → Option M),
      ∀ i round cut y, ReachesCut p r (encode i) round cut y →
        decode round cut y = some i := by
  obtain ⟨enc, dec, correct⟩ := h
  refine ⟨enc, fun round cut y => dec (round + 1) (retain (run ((p round).drop cut) y)), ?_⟩
  rintro i round cut y ⟨u, hits, hr, hb, ht⟩
  have done := ht.join (clean ((p round).drop cut) y)
  rw [List.take_append_drop, List.append_nil] at done
  exact correct i (round + 1) _ (.next hr hb done)

/-- A repeated circuit with one boundary reader for every round. -/
def ReadableFixed (D F M : Type) [DecidableEq D] [DecidableEq F]
    (r : ℕ) (p : Gates (D ⊕ F)) : Prop :=
  ∃ (encode : M → Bits D) (decode : Bits D → Option M),
    ∀ i round x, Reach (fun _ => p) r (encode i) round x → decode x = some i

theorem readableFixed_of_supports {r : ℕ} {p : Gates (D ⊕ F)}
    (S : M → Set (Bits D)) (hne : ∀ i, (S i).Nonempty)
    (hsep : Pairwise fun i j => Disjoint (S i) (S j))
    (hclose : ∀ i x, x ∈ S i → ∀ hits y, hits.length ≤ r →
      Trace p (start x) hits y → retain y ∈ S i) :
    ReadableFixed D F M r p := by
  classical
  let enc := fun i => Classical.choose (hne i)
  let dec := fun x => if h : ∃ i, x ∈ S i then some (Classical.choose h) else none
  refine ⟨enc, dec, ?_⟩
  intro i round x hx
  have mem : x ∈ S i := by
    induction hx with
    | initial => exact Classical.choose_spec (hne i)
    | next _ h tr ih => exact hclose _ _ ih _ _ h tr
  have ex : ∃ j, x ∈ S j := ⟨i, mem⟩
  have eq : Classical.choose ex = i := by
    by_contra ne
    exact Set.disjoint_left.mp (hsep ne) (Classical.choose_spec ex) mem
  simp [dec, ex, eq]

/-- Proposition 10.1 for a repeated circuit with a fixed reader.
The same cut decoder serves across all rounds. -/
theorem readableFixed_at_cut {r : ℕ} {p : Gates (D ⊕ F)}
    (h : ReadableFixed D F M r p) :
    ∃ (encode : M → Bits D) (decode : ℕ → Bits (D ⊕ F) → Option M),
      ∀ i round cut y, ReachesCut (fun _ => p) r (encode i) round cut y →
        decode cut y = some i := by
  obtain ⟨enc, dec, correct⟩ := h
  refine ⟨enc, fun cut y => dec (retain (run (p.drop cut) y)), ?_⟩
  rintro i round cut y ⟨u, hits, hr, hb, ht⟩
  have done := ht.join (clean (p.drop cut) y)
  rw [List.take_append_drop, List.append_nil] at done
  exact correct i (round + 1) _ (.next hr hb done)

end Repair

namespace FaultLayers

/-- Lemma 4.5 in terms of the old and new least levels. -/
theorem changing_one_level {X : Type} {H : X → X → Prop} {u v : X → ℕ}
    {P : X → X} {j h : ℕ} {x y : X} (before : Graded H u) (after : Graded H v)
    (change : OneLevel j u v) (exact_image : ∀ z, v (P z) ≤ u z)
    (step : (h = 0 ∧ y = P x) ∨ (0 < h ∧ Walk H h x y)) :
    v y ≤ u x + h := by
  let m : Macro H u v := ⟨P, j, before, after, change, exact_image⟩
  apply charge m
  rcases step with ⟨rfl, rfl⟩ | step
  · exact Or.inl (.nil _)
  · exact Or.inr step

end FaultLayers

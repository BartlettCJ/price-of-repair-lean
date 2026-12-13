import SweepPhysCells

/-! Coordinate counts for a disturbed exchange before converting the
counts to an H-walk. -/
namespace Sweep

open Repair RepairPacking
variable {m b k l q : ℕ}

private def OtherAddress (t : AddrCoord m b) (j : Wire m b k l q) : Prop :=
  ∃ i, addrWire i = j ∧ i ≠ t

private theorem other_ne_target {t : AddrCoord m b} {j : Wire m b k l q}
    (h : OtherAddress t j) : j ≠ addrWire t := by
  obtain ⟨i, rfl, hi⟩ := h
  simpa using hi

private theorem other_ne_tag {t : AddrCoord m b} {j : Wire m b k l q}
    (h : OtherAddress t j) (i : TagCoord k l q) : j ≠ tagWire i := by
  obtain ⟨d, rfl, _⟩ := h
  simp

private theorem turn_trace_target {i : AddrCoord m b} {u : Bits (TagCoord k l q)}
    {p : Gates (Wire m b k l q)} {x y : Bits (Wire m b k l q)} {hits : List (Wire m b k l q)}
    (hp : Cell p (addrWire i) borrowed (controls (fun _ => False) (fun _ => True)) (turnTest u))
    (tr : Trace p x hits y) (ho : ∀ j ∈ hits, OtherAddress i j) :
    y (addrWire i) = Bool.xor (x (addrWire i)) (turnTest u x) := by
  have hr (j) (h : OtherAddress i j) : Unread p j := by
    obtain ⟨a, rfl, ha⟩ := h
    exact hp.omitCtrl _ (by simpa using ha) (by simp) (by simp)
  have eq := tr.unread _ hr ho x (fun _ _ => rfl) (addrWire i) (fun h => other_ne_target h rfl)
  simpa [hp.exactRun] using eq

private theorem double_damage {i : AddrCoord m b}
    {u v : Tag k l q} {t : TagCoord k l q} (ht : Along t (tagBits u) (tagBits v))
    {p e : Gates (Wire m b k l q)} {A D : Bits (AddrCoord m b)}
    (hp : Cell p (addrWire i) borrowed (controls (fun _ => False) (fun _ => True)) (turnTest (tagBits u)))
    (he : Cell e (tagWire t) borrowed (controls (· ≠ i) (· ≠ t)) (linkTest A D (tagBits u) (tagBits v)))
    {x y : Bits (Wire m b k l q)} {hits : List (Wire m b k l q)}
    (tr : Trace (((p ++ e) ++ p) ++ e) x hits y) :
    gap (tagOf x) (tagOf y) ≤ hits.length+1 ∧
      (gap (addrOf x) (addrOf y) ≤ hits.length ∨
        (gap (addrOf x) (addrOf y) ≤ hits.length+1 ∧
          PairAt (tagBits u) (tagBits v) (tagOf x) ∧
          PairAt (tagBits u) (tagBits v) (tagOf y) ∧
          gap (tagOf x) (tagOf y) ≤ 1)) := by
  classical
  obtain ⟨h₁₂₃, h₄, w, hh₄, tr₁₂₃, tr₄⟩ := tr.split
  obtain ⟨h₁₂, h₃, v', hh₃, tr₁₂, tr₃⟩ := tr₁₂₃.split
  obtain ⟨h₁, h₂, u', hh₂, tr₁, tr₂⟩ := tr₁₂.split
  have hh : hits = ((h₁ ++ h₂) ++ h₃) ++ h₄ := by rw [hh₄, hh₃, hh₂]
  have stable (j : Wire m b k l q) (hi : j ≠ addrWire i) (ht' : j ≠ tagWire t)
      (hb : j ≠ borrowed) (hj : j ∉ hits) : x j = y j := by
    have hn : j ∉ h₁ ∧ j ∉ h₂ ∧ j ∉ h₃ ∧ j ∉ h₄ := by
      simpa [hh, not_or, and_assoc] using hj
    exact (hp.stable tr₁ hi hb hn.1).symm.trans
      ((he.stable tr₂ ht' hb hn.2.1).symm.trans
        ((hp.stable tr₃ hi hb hn.2.2.1).symm.trans (he.stable tr₄ ht' hb hn.2.2.2).symm))
  have aGap : gap (addrBits (observe x).1) (addrBits (observe y).1) ≤ hits.length+1 := by
    simpa [addrOf, Nat.add_comm] using gap_le_changes addrEmbed x y (addrWire i :: hits) (fun j hj => by
      simp only [addrEmbed_apply, List.mem_cons, not_or] at hj
      exact stable _ hj.1 (by simp) (by simp) hj.2)
  have tGap : gap (tagBits (observe x).2) (tagBits (observe y).2) ≤ hits.length+1 := by
    simpa [tagOf, Nat.add_comm] using gap_le_changes tagEmbed x y (tagWire t :: hits) (fun j hj => by
      simp only [tagEmbed_apply, List.mem_cons, not_or] at hj
      exact stable _ (by simp) hj.1 (by simp) hj.2)
  refine ⟨by simpa using tGap, ?_⟩
  by_cases hAll : ∀ j ∈ hits, OtherAddress i j
  · by_cases htarget : x (addrWire i) = y (addrWire i)
    · apply Or.inl
      simpa [addrOf] using gap_le_changes addrEmbed x y hits (fun j hj => by
        by_cases hji : j = i
        · subst j; exact htarget
        · exact stable _ (by simpa using hji) (by simp) (by simp) hj)
    · have hAll₁ j (hj : j ∈ h₁) := hAll j (by simp [hh, hj])
      have hAll₂ j (hj : j ∈ h₂) := hAll j (by simp [hh, hj])
      have hAll₃ j (hj : j ∈ h₃) := hAll j (by simp [hh, hj])
      have hAll₄ j (hj : j ∈ h₄) := hAll j (by simp [hh, hj])
      have tt₁ := turn_trace_target hp tr₁ hAll₁
      have tt₃ := turn_trace_target hp tr₃ hAll₃
      have et₂ := he.stable tr₂ (addrWire_ne_tagWire i t) (addrWire_ne_borrowed i)
        (fun h => other_ne_target (hAll₂ _ h) rfl)
      have et₄ := he.stable tr₄ (addrWire_ne_tagWire i t) (addrWire_ne_borrowed i)
        (fun h => other_ne_target (hAll₄ _ h) rfl)
      have unchanged (j : TagCoord k l q) (hj : j ≠ t) : tagOf x j = tagOf v' j := by
        have h₁' := hp.stable tr₁ (tagWire_ne_addrWire j i) (tagWire_ne_borrowed j)
          (fun h => other_ne_tag (hAll₁ _ h) j rfl)
        have h₂' := he.stable tr₂ (show tagWire j ≠ tagWire t from by simpa using hj)
          (tagWire_ne_borrowed j) (fun h => other_ne_tag (hAll₂ _ h) j rfl)
        exact h₁'.symm.trans h₂'.symm
      have hx : PairAt (tagBits u) (tagBits v) (tagOf x) := by
        by_contra hx
        have hv : ¬ PairAt (tagBits u) (tagBits v) (tagOf v') := by
          rw [ht.pair] at hx ⊢
          exact fun hv => hx (fun j hj => (unchanged j hj).trans (hv j hj))
        have hfalse : turnTest (tagBits u) x = false := bit_false (fun h => hx (.inl h))
        have hfalse' : turnTest (tagBits u) v' = false := bit_false (fun h => hv (.inl h))
        rw [hfalse, Bool.xor_false] at tt₁
        rw [hfalse', Bool.xor_false] at tt₃
        exact htarget (tt₁.symm.trans (et₂.symm.trans (tt₃.symm.trans et₄.symm)))
      have allRest (j : TagCoord k l q) (hj : j ≠ t) : tagOf x j = tagOf y j :=
        stable _ (by simp) (by simpa using hj) (by simp)
          (fun h => other_ne_tag (hAll _ h) j rfl)
      have hy : PairAt (tagBits u) (tagBits v) (tagOf y) := by
        rw [ht.pair] at hx ⊢
        exact fun j hj => (allRest j hj).symm.trans (hx j hj)
      exact Or.inr ⟨by simpa using aGap, hx, hy, gap_le_one t allRest⟩
  · obtain ⟨j, h⟩ := not_forall.mp hAll
    have hj : j ∈ hits := by_contra fun hn => h fun hm => (hn hm).elim
    have hbad : ¬ OtherAddress i j := fun hq => h fun _ => hq
    obtain ⟨before, after, heq⟩ := List.append_of_mem hj
    have hbound := gap_le_changes addrEmbed x y (addrWire i :: (before ++ after)) (fun d hd => by
      simp only [addrEmbed_apply, List.mem_cons, not_or] at hd
      have hne : addrWire d ≠ j := fun h => hbad ⟨d, h, by simpa using hd.1⟩
      exact stable _ hd.1 (by simp) (by simp) (by simpa [heq, hne] using hd.2))
    apply Or.inl
    simpa [addrOf, heq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound


/-- Lemma 4.2, tag exchange. The clean computation is the stated swap. -/
theorem tagSwap_damage (a : Addr m b) {u v : Tag k l q} (h : TagEdge u v) :
    ∃ p : Gates (Wire m b k l q),
      (∀ x, observe (run p x) = Equiv.swap (a,u) (a,v) (observe x)) ∧
      ∀ {x y hits}, Trace p x hits y → 0 < hits.length →
        gap (tagOf x) (tagOf y) ≤ hits.length+1 ∧ gap (addrOf x) (addrOf y) ≤ hits.length := by
  classical
  obtain ⟨t, ht⟩ := tagEdge_along h
  obtain ⟨p, hp⟩ := tagCell ht (addrBits a)
  refine ⟨p, tagCell_exact ht a hp, ?_⟩
  intro x y hits tr _
  constructor
  · have h := gap_le_changes tagEmbed x y (tagWire t :: hits) (fun i hi => by
      simp only [tagEmbed_apply, List.mem_cons, not_or] at hi
      exact (hp.stable tr hi.1 (tagWire_ne_borrowed i) hi.2).symm)
    simpa [tagOf, Nat.add_comm] using h
  · exact gap_le_changes addrEmbed x y hits (fun i hi =>
      (hp.stable tr (addrWire_ne_tagWire i t) (addrWire_ne_borrowed i) hi).symm)

/-- Lemma 4.2, double exchange. The second alternative exposes the exact
exceptional tags together with the one-tag-difference bound. -/
theorem doubleSwap_damage {a d : Addr m b} {u v : Tag k l q}
    (ha : addrDist a d = 1) (ht : TagEdge u v) :
    ∃ p : Gates (Wire m b k l q),
      (∀ x, observe (run p x) =
        (Equiv.swap (a,u) (d,u) * Equiv.swap (a,v) (d,v)) (observe x)) ∧
      ∀ {x y hits}, Trace p x hits y → 0 < hits.length →
        gap (tagOf x) (tagOf y) ≤ hits.length+1 ∧
          (gap (addrOf x) (addrOf y) ≤ hits.length ∨
            (gap (addrOf x) (addrOf y) ≤ hits.length+1 ∧
              ((observe x).2 = u ∨ (observe x).2 = v) ∧
              ((observe y).2 = u ∨ (observe y).2 = v) ∧
              gap (tagOf x) (tagOf y) ≤ 1)) := by
  classical
  obtain ⟨i, hi⟩ := addrEdge_along ha
  obtain ⟨t, htag⟩ := tagEdge_along ht
  obtain ⟨p, hp⟩ := turnCell i (tagBits u)
  obtain ⟨e, he⟩ := linkCell hi htag
  refine ⟨((p ++ e) ++ p) ++ e, doubleCell_exact hi htag hp he, ?_⟩
  intro x y hits tr _
  obtain ⟨hg, had | ⟨had, hx, hy, htag'⟩⟩ := double_damage htag hp he tr
  · exact ⟨hg, Or.inl had⟩
  · have pair (z : Bits (Wire m b k l q))
        (hz : PairAt (tagBits u) (tagBits v) (tagOf z)) :
        (observe z).2 = u ∨ (observe z).2 = v := by
      rcases hz with h | h
      · exact Or.inl (by simp [observe, h])
      · exact Or.inr (by simp [observe, h])
    exact ⟨hg, Or.inr ⟨had, pair x hx, pair y hy, htag'⟩⟩

end Sweep

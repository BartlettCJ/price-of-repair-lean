import SweepPhysCells

/-! Physical compilation of the sweep moves. The bounds apply to the
entire elementary trace, including hits inside the compiled cells. -/
namespace Sweep

open Repair RepairPacking
variable {m b k l q : ℕ}

theorem implements_id (c : ℕ) : Implements c (1 : Equiv.Perm (Point m b k l q)) := by
  refine ⟨[], fun {x y hits} tr => ?_⟩
  cases hits with
  | nil => exact Or.inl ⟨rfl, congrArg observe tr.clean_eq⟩
  | cons j hits =>
    exact Or.inr ⟨by simp, walk_on_hits fun _ _ hn => (tr.passive (by simp [Passive]) hn _ rfl).symm⟩

theorem implements_tagSwap {c : ℕ} (a : Addr m b) {u v : Tag k l q}
    (h : TagEdge u v) : Implements c (Equiv.swap (a, u) (a, v)) := by
  classical
  obtain ⟨t, ht⟩ := tagEdge_along h
  obtain ⟨p, hp⟩ := tagCell ht (addrBits a)
  refine ⟨p, fun {x y hits} tr => ?_⟩
  cases hits with
  | nil =>
    left
    exact ⟨rfl, (congrArg observe tr.clean_eq).trans (tagCell_exact ht a hp x)⟩
  | cons j hits =>
    right
    refine ⟨by simp, bounded_walk ?_ ?_⟩
    · simpa [addrOf] using gap_le_changes addrEmbed x y (j :: hits) (fun i hi =>
        (hp.stable tr (addrWire_ne_tagWire i t) (addrWire_ne_borrowed i) hi).symm)
    · have hb := gap_le_changes tagEmbed x y (tagWire t :: j :: hits) (fun i hi => by
        simp only [tagEmbed_apply, List.mem_cons, not_or] at hi
        exact (hp.stable tr hi.1 (tagWire_ne_borrowed i) (by simp only [List.mem_cons, not_or]; exact hi.2)).symm)
      simpa [tagOf] using hb.trans (by simp; omega :
        (tagWire (m := m) (b := b) t :: j :: hits).length ≤ 2*(j :: hits).length)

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

private theorem local_double_walk {c : ℕ} {i : AddrCoord m b}
    {u v : Tag k l q} {t : TagCoord k l q} (ht : Along t (tagBits u) (tagBits v))
    (huc : RepairMulti.weight u.1 = c) (hvc : RepairMulti.weight v.1 = c)
    {p e : Gates (Wire m b k l q)} {A D : Bits (AddrCoord m b)}
    (hp : Cell p (addrWire i) borrowed (controls (fun _ => False) (fun _ => True)) (turnTest (tagBits u)))
    (he : Cell e (tagWire t) borrowed (controls (· ≠ i) (· ≠ t)) (linkTest A D (tagBits u) (tagBits v)))
    {x y : Bits (Wire m b k l q)} {hits : List (Wire m b k l q)}
    (tr : Trace (((p ++ e) ++ p) ++ e) x hits y) (hpos : 0 < hits.length) :
    FaultLayers.Walk (H c) hits.length (observe x) (observe y) := by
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
  have ordinary (ha : gap (addrBits (observe x).1) (addrBits (observe y).1) ≤ hits.length) :=
    bounded_walk (c := c) ha (tGap.trans (by omega))
  by_cases hAll : ∀ j ∈ hits, OtherAddress i j
  · by_cases htarget : x (addrWire i) = y (addrWire i)
    · apply ordinary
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
      have weight_c {s : Bits (Wire m b k l q)} (hs : PairAt (tagBits u) (tagBits v) (tagOf s)) :
          RepairMulti.weight (observe s).2.1 = c := by
        rcases hs with h | h <;> simp [observe, h, huc, hvc]
      have htags : gap (tagBits (observe x).2) (tagBits (observe y).2) ≤ 1 := by
        simpa using gap_le_one t allRest
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hn]
      apply central_walk (ht := htags.trans (by decide)) (hx := weight_c hx) (hy := weight_c hy)
      omega
  · obtain ⟨j, h⟩ := not_forall.mp hAll
    have hj : j ∈ hits := by_contra fun hn => h fun hm => (hn hm).elim
    have hbad : ¬ OtherAddress i j := fun hq => h fun _ => hq
    obtain ⟨before, after, heq⟩ := List.append_of_mem hj
    have hbound := gap_le_changes addrEmbed x y (addrWire i :: (before ++ after)) (fun d hd => by
      simp only [addrEmbed_apply, List.mem_cons, not_or] at hd
      have hne : addrWire d ≠ j := fun h => hbad ⟨d, h, by simpa using hd.1⟩
      exact stable _ hd.1 (by simp) (by simp) (by simpa [heq, hne] using hd.2))
    apply ordinary
    simpa [addrOf, heq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound

/-- The selected address edge is exchanged at each of the two adjacent
central tags. Both swaps are compiled into one four-cell operation. -/
theorem implements_doubleSwap {c : ℕ} {a d : Addr m b} {u v : Tag k l q}
    (ha : addrDist a d = 1) (ht : TagEdge u v)
    (hu : RepairMulti.weight u.1 = c) (hv : RepairMulti.weight v.1 = c) :
    Implements c (Equiv.swap (a, u) (d, u) * Equiv.swap (a, v) (d, v)) := by
  classical
  obtain ⟨i, hi⟩ := addrEdge_along ha
  obtain ⟨t, htag⟩ := tagEdge_along ht
  obtain ⟨p, hp⟩ := turnCell i (tagBits u)
  obtain ⟨e, he⟩ := linkCell hi htag
  refine ⟨((p ++ e) ++ p) ++ e, fun {x y hits} tr => ?_⟩
  cases hits with
  | nil =>
    left
    exact ⟨rfl, (congrArg observe tr.clean_eq).trans (doubleCell_exact hi htag hp he x)⟩
  | cons j hits =>
    right
    exact ⟨by simp, local_double_walk htag hu hv hp he tr (by simp)⟩

private theorem trace_flips_front {W : Type} [DecidableEq W]
    {p : Gates W} {x y : Bits W} {hits : List W} (tr : Trace p x hits y)
    (hp : ∀ g ∈ p, g.controls = []) :
    ∃ z, y = run p z ∧ ∀ j, j ∉ hits → x j = z j := by
  induction tr with
  | done x => exact ⟨x, rfl, fun _ _ => rfl⟩
  | hit i _ ih =>
    obtain ⟨z, he, h⟩ := ih hp
    refine ⟨z, he, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    simpa [hj.1] using h j hj.2
  | @gate p x hits y g _ ih =>
    obtain ⟨z, he, h⟩ := ih (fun a ha => hp a (by simp [ha]))
    have hcontrol := hp g (by simp)
    have flip (w : Bits W) : act g w = toggle g.target true w := by simp [act, hcontrol]
    have inv (w : Bits W) : act g (act g w) = w := by rw [flip, flip, toggle_twice]
    refine ⟨act g z, by simpa [run, inv] using he, fun j hj => ?_⟩
    have eq := h j hj
    rw [flip] at eq ⊢
    by_cases htarget : j = g.target
    · subst j
      simp only [toggle_at, Bool.xor_true] at eq ⊢
      rw [← eq]
      simp
    · simpa [htarget] using eq

private theorem run_flips {W : Type} [DecidableEq W] {l : List W} (hl : l.Nodup)
    (x : Bits W) (j : W) : run (l.map flipGate) x j = if j ∈ l then !x j else x j := by
  induction l generalizing x with
  | nil => simp [run]
  | cons i l ih =>
    have ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, run, ih hl']
    by_cases hj : j = i
    · subst j; simp [act, flipGate, hi, Bool.xor_true]
    · simp [act, flipGate, hj]

theorem complement_exact (x : Bits (Wire m b k l q)) :
    observe (run (complementGates m b k l q) x) = complementV (observe x) := by
  classical
  let ts : List (Wire m b k l q) := (List.finRange k).map fun i => tagWire (.inl i)
  have ht : ts.Nodup := (List.nodup_finRange k).map (by intro i j h; simpa using h)
  have eq (j : Wire m b k l q) :
      run (complementGates m b k l q) x j = if j ∈ ts then !x j else x j := by
    simpa [complementGates, ts, List.map_map, Function.comp_def] using run_flips ht x j
  have mem (j : Wire m b k l q) : j ∈ ts ↔ ∃ i : Fin k, tagWire (.inl i) = j := by
    simp [ts]
  apply Prod.ext
  · apply Prod.ext <;> funext j
    · change run (complementGates m b k l q) x (addrWire (.inl j)) = _
      rw [eq]; simp [mem, complementV, observe, bitsAddr, addrOf]
    · change run (complementGates m b k l q) x (addrWire (.inr j)) = _
      rw [eq]; simp [mem, complementV, observe, bitsAddr, addrOf]
  · apply Prod.ext
    · funext j
      change run (complementGates m b k l q) x (tagWire (.inl j)) = _
      rw [eq]; simp [mem, complementV, observe, bitsTag, tagOf]
    · apply Prod.ext <;> funext j
      · change run (complementGates m b k l q) x (tagWire (.inr (.inl j))) = _
        rw [eq]; simp [mem, complementV, observe, bitsTag, tagOf]
      · change run (complementGates m b k l q) x (tagWire (.inr (.inr j))) = _
        rw [eq]; simp [mem, complementV, observe, bitsTag, tagOf]

/-- Move hits on the terminal NOT list back to its entrance, including
hits on its final cut and hits on the retained borrowed wire. -/
theorem complement_trace {c : ℕ} {x y : Bits (Wire m b k l q)} {hits : List (Wire m b k l q)}
    (tr : Trace (complementGates m b k l q) x hits y) :
    ∃ u, FaultLayers.Walk (H c) hits.length (observe x) u ∧ observe y = complementV u := by
  obtain ⟨z, hy, hz⟩ := trace_flips_front tr (by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    rfl)
  exact ⟨observe z, walk_on_hits fun j _ => hz j, by rw [hy, complement_exact]⟩

theorem weight_complementV (u : Point m b k l q) :
    RepairMulti.weight (complementV u).2.1 = k - RepairMulti.weight u.2.1 := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin k))) (fun i => u.2.1 i ≠ false)
  have he (i : Fin k) : (!u.2.1 i) ≠ false ↔ ¬ (u.2.1 i ≠ false) := by
    cases u.2.1 i <;> decide
  simp_rw [← he] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  change ((Finset.univ.filter (fun i => (!u.2.1 i) ≠ false)).card) =
    k - (Finset.univ.filter (fun i => u.2.1 i ≠ false)).card
  omega

end Sweep

#print axioms Sweep.implements_tagSwap
#print axioms Sweep.implements_doubleSwap
#print axioms Sweep.complement_trace
#print axioms Sweep.stores_of_sweep

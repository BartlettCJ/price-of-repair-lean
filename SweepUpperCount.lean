import MemoryUpper
import PackingVolume

namespace Repair

open Finset RepairIso RepairPacking

variable {D F M : Type} [DecidableEq D] [DecidableEq F]

private def reorderSweep {d : ℕ} (e : D ≃ Fin d) : Bits D ≃ Cube d where
  toFun x i := x (e.symm i)
  invFun z j := z (e j)
  left_inv x := funext fun i => by simp
  right_inv z := funext fun i => by simp

/-- The number of available first-cut states is the sum of the retained
neighbourhood sizes, one term for every allowed flag pattern. -/
private theorem firstCutSweepCount {d b r : ℕ} (e : D ≃ Fin d) (f : F ≃ Fin b)
    (p : Gates (D ⊕ F)) (A B : Finset (Cube d))
    (hclose : ∀ x ∈ A, ∀ l y, l.length ≤ r →
      Trace p (start ((reorderSweep e).symm x)) l y → reorderSweep e (retain y) ∈ B) :
    (∑ i ∈ range (r+1), b.choose i * (neighbourhood A (r-i)).card) ≤ B.card * 2^b := by
  classical
  let flags (i : ℕ) := (univ : Finset (Cube b)).filter fun w => dist w zero = i
  let region (i : ℕ) := neighbourhood A (r-i) ×ˢ flags i
  let E : Bits (D ⊕ F) ≃ Cube d × Cube b :=
    splitWord.trans ((reorderSweep e).prodCongr (reorderSweep f))
  let P : Cube d × Cube b → Cube d × Cube b := fun z => E (run p (E.symm z))
  have hP : Function.Injective P := E.injective.comp ((run_injective p).comp E.symm.injective)
  have hdisj : (range (r+1)).toSet.PairwiseDisjoint region := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro w wi wj
    exact hij ((mem_filter.mp (mem_product.mp wi).2).2.symm.trans
      (mem_filter.mp (mem_product.mp wj).2).2)
  have hbound : ((range (r+1)).biUnion region).card ≤ (B ×ˢ (univ : Finset (Cube b))).card := by
    apply card_le_card_of_injOn P _ hP.injOn
    rintro ⟨z,w⟩ hz
    obtain ⟨i, hi, hreg⟩ := mem_biUnion.mp hz
    obtain ⟨hnear, hflag⟩ := mem_product.mp hreg
    obtain ⟨x, hx, hdist⟩ := mem_neighbourhood.mp hnear
    change dist z x ≤ r-i at hdist
    have hwt : dist w zero = i := (mem_filter.mp hflag).2
    let dataHits : Finset (Fin d) := univ.filter fun j => z j ≠ x j
    let flagHits : Finset (Fin b) := univ.filter fun j => w j ≠ zero j
    let D' : Fin d ↪ D ⊕ F := e.symm.toEmbedding.trans (Function.Embedding.inl : D ↪ D ⊕ F)
    let F' : Fin b ↪ D ⊕ F := f.symm.toEmbedding.trans (Function.Embedding.inr : F ↪ D ⊕ F)
    let hits := (dataHits.map D') ∪ (flagHits.map F')
    have hcard : hits.card ≤ r := by
      apply (card_union_le _ _).trans
      rw [card_map, card_map]
      change dist z x + dist w zero ≤ r
      have hi' := mem_range.mp hi
      omega
    let source := start ((reorderSweep e).symm x) (F := F)
    let target := E.symm (z,w)
    have agree (j : D ⊕ F) (hj : j ∉ hits) : source j = target j := by
      cases j with
      | inl j =>
        change x (e j) = z (e j)
        by_contra he
        have hd : e j ∈ dataHits := mem_filter.mpr ⟨mem_univ _, Ne.symm he⟩
        exact hj (mem_union_left _ (mem_map.mpr ⟨e j, hd, by simp [D']⟩))
      | inr j =>
        change false = w (f j)
        by_contra he
        have hf : f j ∈ flagHits := mem_filter.mpr ⟨mem_univ _, Ne.symm he⟩
        exact hj (mem_union_right _ (mem_map.mpr ⟨f j, hf, by simp [F']⟩))
    obtain ⟨l, hl, htr⟩ := firstCutTrace p hits source target agree
    exact mem_product.mpr ⟨hclose x hx l _ (hl.trans hcard) htr, mem_univ _⟩
  rw [card_biUnion hdisj] at hbound
  simpa [region, flags, card_layer, Nat.mul_comm, Fintype.card_pi_const] using hbound

/-- Uniform strict expansion below volume `V` forces each message's support
to reach at least `V`, including when the physical circuit changes with time. -/
theorem Stores.card_mul_le_of_first_cut {r V : ℕ} {p : ℕ → Gates (D ⊕ F)}
    [Finite D] [Finite F] [Finite M] (hStore : Stores D F M r p) (hV : 0 < V)
    (hexpand : ∀ A : Finset (Cube (Nat.card D)), A.Nonempty → A.card ≤ V →
      2^(Nat.card F) * A.card <
        ∑ i ∈ range (r+1), (Nat.card F).choose i * (neighbourhood A (r-i)).card) :
    Nat.card M * V ≤ 2^(Nat.card D) := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite M
  let d := Nat.card D
  let b := Nat.card F
  let e : D ≃ Fin d := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let f : F ≃ Fin b := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  obtain ⟨S, hne, hdisj, hclosed⟩ := hStore
  let T (t : ℕ) (m : M) : Finset (Cube d) :=
    univ.filter fun z => (reorderSweep e).symm z ∈ S t m
  have memT (t m z) : z ∈ T t m ↔ (reorderSweep e).symm z ∈ S t m := by simp [T]
  have nonemptyT (t m) : (T t m).Nonempty := by
    obtain ⟨x, hx⟩ := hne t m
    exact ⟨reorderSweep e x, (memT t m _).mpr (by simpa using hx)⟩
  have step (t m) {A : Finset (Cube d)} (hA : A ⊆ T t m) (hA0 : A.Nonempty)
      (hAV : A.card ≤ V) : A.card < (T (t+1) m).card := by
    have hclose (z) (hz : z ∈ A) (l y) (hl : l.length ≤ r)
        (htr : Trace (p t) (start ((reorderSweep e).symm z)) l y) :
        reorderSweep e (retain y) ∈ T (t+1) m :=
      (memT (t+1) m _).mpr (by simpa using hclosed t m _ ((memT t m _).mp (hA hz)) l y hl htr)
    have hbound := firstCutSweepCount e f (p t) A (T (t+1) m) hclose
    have hlt := (hexpand A hA0 hAV).trans_le hbound
    rw [mul_comm ((T (t+1) m).card), Nat.mul_lt_mul_left (by positivity)] at hlt
    exact hlt
  have progress (t m) : min (t+1) V ≤ (T t m).card := by
    induction t with
    | zero => exact (min_le_left ..).trans (card_pos.mpr (nonemptyT 0 m))
    | succ t ih =>
      let w := min (t+1) V
      have hw : 0 < w := lt_min (by omega) hV
      obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq ih
      have hcore := step t m hA (card_pos.mp (hcard.symm ▸ hw))
        (hcard.symm ▸ min_le_right (t+1) V)
      rw [hcard] at hcore
      omega
  have allLarge (m) : V ≤ (T V m).card := by
    simpa [min_eq_right (Nat.le_succ V)] using progress V m
  have hsep : (univ : Finset M).toSet.PairwiseDisjoint (T V) := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun z ha hb =>
      Set.disjoint_left.mp (hdisj V hab) ((memT V a z).mp ha) ((memT V b z).mp hb)
  change Nat.card M * V ≤ 2^d
  calc
    _ = ∑ _m : M, V := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ m : M, (T V m).card := sum_le_sum fun m _ => allLarge m
    _ = (univ.biUnion (T V)).card := (card_biUnion hsep).symm
    _ ≤ _ := card_le_cube _

/-- The first-cut count with the finite coordinate identifications exposed. -/
theorem firstCut_count {d b r : ℕ} (e : D ≃ Fin d) (f : F ≃ Fin b)
    (p : Gates (D ⊕ F)) (A B : Finset (Cube d))
    (hclose : ∀ x ∈ A, ∀ l y, l.length ≤ r →
      Trace p (start (fun j => x (e j))) l y → (fun i => retain y (e.symm i)) ∈ B) :
    (∑ i ∈ range (r+1), b.choose i * (neighbourhood A (r-i)).card) ≤ B.card * 2^b :=
  firstCutSweepCount e f p A B hclose

end Repair

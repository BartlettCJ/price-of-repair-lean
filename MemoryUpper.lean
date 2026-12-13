import MemoryAttack
import Iso
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace Repair

open RepairIso

variable {D F M : Type} [DecidableEq D] [DecidableEq F]

/-- Change the indexing of a retained word along an equivalence of wires. -/
private def reorder {d : ℕ} (e : D ≃ Fin d) : Bits D ≃ Cube d where
  toFun x i := x (e.symm i)
  invFun z j := z (e j)
  left_inv x := funext fun i => by simp
  right_inv z := funext fun i => by simp

private def oneFlag (f : F) : Bits F := fun j => decide (j = f)

private theorem flag_injective : Function.Injective (oneFlag (F := F)) := by
  intro f g h
  have he := congrFun h f
  simpa [oneFlag] using he

/-- Count first-cut attacks on all retained words in `A`. The flags-zero
attacks fill its retained neighbourhood. Raising exactly one flag adds
`A.card` new states for each flag. -/
private theorem firstCutCount {d r : ℕ} [Fintype F] (hr : 1 ≤ r) (e : D ≃ Fin d)
    (p : Gates (D ⊕ F)) (A B : Finset (Cube d))
    (hclose : ∀ x ∈ A, ∀ l y, l.length ≤ r →
      Trace p (start ((reorder e).symm x)) l y → reorder e (retain y) ∈ B) :
    (neighborhood A).card + A.card * Fintype.card F ≤ B.card * 2^(Fintype.card F) := by
  classical
  let zero : Bits F := fun _ => false
  let hit : F ↪ Bits F := ⟨oneFlag, flag_injective⟩
  let raised := (Finset.univ : Finset F).map hit
  let I := neighborhood A ×ˢ ({zero} : Finset (Bits F))
  let J := A ×ˢ raised
  let E : Bits (D ⊕ F) ≃ Cube d × Bits F :=
    splitWord.trans ((reorder e).prodCongr (Equiv.refl _))
  let P : Cube d × Bits F → Cube d × Bits F := fun z => E (run p (E.symm z))
  have hP : Function.Injective P := E.injective.comp ((run_injective p).comp E.symm.injective)
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro z hI hJ
    have hzero : z.2 = zero := Finset.mem_singleton.mp (Finset.mem_product.mp hI).2
    obtain ⟨f, _, hf⟩ := Finset.mem_map.mp (Finset.mem_product.mp hJ).2
    have hd := congrFun (hf.trans hzero) f
    simp [hit, oneFlag, zero] at hd
  have hbound : (I ∪ J).card ≤ (B ×ˢ (Finset.univ : Finset (Bits F))).card := by
    apply Finset.card_le_card_of_injOn P _ hP.injOn
    rintro ⟨z,f⟩ hz
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hz with hI | hJ
    · obtain ⟨hn, hf⟩ := Finset.mem_product.mp hI
      have hzero : f = zero := Finset.mem_singleton.mp hf
      subst f
      obtain ⟨x, hx, hnear⟩ := mem_neighborhood.mp hn
      change reorder e (retain (run p (start ((reorder e).symm z)))) ∈ B
      rcases hnear with rfl | ⟨i, hi⟩
      · exact hclose x hx [] _ (Nat.zero_le r) (clean p _)
      · have hDiff (j : D) (hj : j ≠ e.symm i) :
            (reorder e).symm x j = (reorder e).symm z j :=
          hi (e j) (fun h => hj (by simpa using congrArg e.symm h))
        obtain ⟨l, hl, htr⟩ := firstCutRetained (F := F) p hDiff
        exact hclose x hx l _ (hl.trans hr) htr
    · obtain ⟨hx, hf⟩ := Finset.mem_product.mp hJ
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hf
      change hit i = f at hi
      subst f
      let source : Bits (D ⊕ F) := start ((reorder e).symm z)
      let target : Bits (D ⊕ F) := splitWord.symm ((reorder e).symm z, oneFlag i)
      have agree (j : D ⊕ F) (hj : j ∉ ({Sum.inr i} : Finset (D ⊕ F))) :
          source j = target j := by
        cases j with
        | inl j => rfl
        | inr j =>
          have hji : j ≠ i := by simpa using hj
          simp [source, target, start, splitWord, oneFlag, hji]
      obtain ⟨l, hl, htr⟩ := firstCutTrace p {Sum.inr i} source target agree
      have hl' : l.length ≤ 1 := by simpa using hl
      exact hclose z hx l _ (hl'.trans hr) htr
  rw [Finset.card_union_of_disjoint hIJ] at hbound
  simpa [I, J, raised, Fintype.card_fun] using hbound

/-- A time-dependent schedule that tolerates one flip with two flags packs
at most `2^d / V_d(k)` messages whenever `3*k+2 < d`. -/
theorem Stores.card_mul_volume_le {r k : ℕ} {p : ℕ → Gates (D ⊕ F)}
    [Finite D] [Finite F] [Finite M] (hStore : Stores D F M r p) (hr : 1 ≤ r)
    (hF : Nat.card F = 2) (hk : 3*k+2 < Nat.card D) :
    Nat.card M * (∑ i ∈ Finset.range (k+1), (Nat.card D).choose i) ≤ 2^(Nat.card D) := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite M
  let d := Nat.card D
  let e : D ≃ Fin d := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let V := ∑ i ∈ Finset.range (k+1), d.choose i
  have hV : 0 < V := by
    rw [show V = volume d (k+1) from (volume_eq_sum d _).symm]
    have hm := volume_mono d (show 1 ≤ k+1 by omega)
    simpa using hm
  have hF' : Fintype.card F = 2 := by simpa [Nat.card_eq_fintype_card] using hF
  obtain ⟨S, hne, hdisj, hclosed⟩ := hStore
  let T (t : ℕ) (m : M) : Finset (Cube d) :=
    Finset.univ.filter fun z => (reorder e).symm z ∈ S t m
  have memT (t m z) : z ∈ T t m ↔ (reorder e).symm z ∈ S t m := by simp [T]
  have nonemptyT (t m) : (T t m).Nonempty := by
    obtain ⟨x, hx⟩ := hne t m
    exact ⟨reorder e x, (memT t m _).mpr (by simpa using hx)⟩
  have step (t m) {A : Finset (Cube d)} (hA : A ⊆ T t m) (hA0 : A.Nonempty)
      (hAV : A.card ≤ V) : A.card < (T (t+1) m).card := by
    have hclose (z) (hz : z ∈ A) (l y) (hl : l.length ≤ r)
        (htr : Trace (p t) (start ((reorder e).symm z)) l y) :
        reorder e (retain y) ∈ T (t+1) m :=
      (memT (t+1) m _).mpr (by simpa using hclosed t m _ ((memT t m _).mp (hA hz)) l y hl htr)
    have hbound := firstCutCount hr e (p t) A (T (t+1) m) hclose
    have hexpand : 2*A.card < (neighborhood A).card := by
      by_contra! h
      exact (not_lt_of_ge hAV) (volume_lt_card_of_small_neighborhood hA0 h hk)
    rw [hF'] at hbound
    norm_num at hbound
    omega
  have progress (t m) : min (t+1) V ≤ (T t m).card := by
    induction t with
    | zero => exact (min_le_left ..).trans (Finset.card_pos.mpr (nonemptyT 0 m))
    | succ t ih =>
      let w := min (t+1) V
      have hw : 0 < w := lt_min (by omega) hV
      obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq ih
      have hcore := step t m hA (Finset.card_pos.mp (hcard.symm ▸ hw))
        (hcard.symm ▸ min_le_right (t+1) V)
      rw [hcard] at hcore
      omega
  have allLarge (m) : V ≤ (T V m).card := by
    simpa [min_eq_right (Nat.le_succ V)] using progress V m
  have hsep : (Finset.univ : Finset M).toSet.PairwiseDisjoint (T V) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun z ha hb =>
      Set.disjoint_left.mp (hdisj V hab) ((memT V a z).mp ha) ((memT V b z).mp hb)
  change Nat.card M * V ≤ 2^d
  calc
    _ = ∑ _m : M, V := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ m : M, (T V m).card := Finset.sum_le_sum fun m _ => allLarge m
    _ = (Finset.univ.biUnion (T V)).card := (Finset.card_biUnion hsep).symm
    _ ≤ _ := card_le_cube _

end Repair

#print axioms Repair.Stores.card_mul_volume_le

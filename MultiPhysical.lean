import MultiPhysicalWalk
import Cells
import Memory

namespace RepairMulti

open Repair RepairPacking RepairCircuits

variable {m l b : ℕ}

/-- A circuit realizes a macro if every trace satisfies the local charge
rule on the main state, regardless of the borrowed bit. -/
def ImplementsMacro (π : Equiv.Perm (Point m l b)) : Prop :=
  ∃ p : Gates (Wire m l b), ∀ {x y hits}, Trace p x hits y →
    FaultLayers.Walk H hits.length (π (observe x)) (observe y) ∨
      (0 < hits.length ∧ FaultLayers.Walk H hits.length (observe x) (observe y))

theorem implementsMacro_refl : ImplementsMacro (1 : Equiv.Perm (Point m l b)) := by
  refine ⟨[], fun {_ _ _} tr => Or.inl (walk_on_hits ?_)⟩
  intro j _ hj
  exact (tr.passive (by simp [Passive]) hj _ rfl).symm

private theorem implementsMacro_cell {π : Equiv.Perm (Point m l b)}
    {p : Gates (Wire m l b)} {t : Wire m l b} {c : Wire m l b → Prop} {f : Bits (Wire m l b) → Bool}
    (a : Cell p t borrowed c f)
    (hide : isFlag t = true → ∀ j, isFlag j = true → j ≠ t → ¬ c j)
    (ideal : ∀ s, observe (run p s) = π (observe s)) : ImplementsMacro π := by
  refine ⟨p, fun {x y hits} tr => ?_⟩
  by_cases h : ∃ j ∈ hits, CanPair t j
  · obtain ⟨j, hj, hp⟩ := h
    have hl : 0 < hits.length := by
      cases hits with
      | nil => simp at hj
      | cons => simp
    exact Or.inr ⟨hl, walk_with_target ⟨j, hj, hp⟩ fun k kb kt kl => (a.stable tr kt kb kl).symm⟩
  · have unread (j : Wire m l b) (hj : j ∈ hits) : Unread p j := by
      have hbad : ¬ CanPair t j := fun hp => h ⟨j, hj, hp⟩
      have hne : j ≠ t := fun h => hbad (Or.inl h.symm)
      have ht : isFlag t = true := by
        cases hf : isFlag t
        · exact (hbad (Or.inr (Or.inl hf))).elim
        · rfl
      have hf : isFlag j = true := by
        cases he : isFlag j
        · exact (hbad (Or.inr (Or.inr he))).elim
        · rfl
      have hb : j ≠ borrowed := by rintro rfl; simp [borrowed, isFlag] at hf
      exact a.omitCtrl j hne hb (hide ht j hf hne)
    left
    rw [← ideal x]
    apply walk_on_hits
    intro j _ hj
    exact (tr.unread (· ∈ hits) unread (fun _ h => h) x (fun _ _ => rfl) j hj).symm

private theorem observe_toggle_congr {x y : Bits (Wire m l b)} (h : observe x = observe y)
    (i : Wire m l b) (v : Bool) : observe (toggle i v x) = observe (toggle i v y) := by
  apply observe_congr
  intro j hj
  simp only [toggle, congr_of_observe_eq h hj]

private theorem implementsMacro_swap_lift (a z : Point m l b) (t : Wire m l b)
    (ht : isFlag t = false) (hb : t ≠ borrowed)
    (hAlong : Along t (liftPoint a false) (liftPoint z false)) :
    ImplementsMacro (Equiv.swap a z) := by
  classical
  let C (j : Wire m l b) := j ≠ borrowed ∧ j ≠ t
  let test (s : Bits (Wire m l b)) := bit (∀ j, C j → s j = liftPoint a false j)
  have spec (s : Bits (Wire m l b)) : test s = true ↔ ∀ j, C j → s j = liftPoint a false j := bit_iff
  obtain ⟨p, hp⟩ := makeCell t borrowed C (liftPoint a false) test hb
    (fun h => h.2 rfl) (fun h => h.1 rfl) spec
  have whenOn (s : Bits (Wire m l b)) : test s = true ↔ observe s = a ∨ observe s = z := by
    have hr (j : Wire m l b) (hj : j ≠ borrowed) : s j = liftPoint (observe s) false j :=
      congr_of_observe_eq (by simp) hj
    have hRead : test s = true ↔ PairAt (liftPoint a false) (liftPoint z false) (liftPoint (observe s) false) := by
      rw [spec, hAlong.pair]
      constructor
      · intro h j hj
        by_cases hborrow : j = borrowed
        · subst j
          rfl
        · exact (hr j hborrow).symm.trans (h j ⟨hborrow, hj⟩)
      · exact fun h j hj => (hr j hj.1).trans (h j hj.2)
    rw [hRead]
    constructor
    · rintro (he | he)
      · exact Or.inl (by simpa only [observe_liftPoint] using congrArg observe he)
      · exact Or.inr (by simpa only [observe_liftPoint] using congrArg observe he)
    · rintro (he | he)
      · exact Or.inl (by rw [he])
      · exact Or.inr (by rw [he])
  refine implementsMacro_cell hp (by simp [ht]) (fun s => ?_)
  rw [hp.exactRun]
  by_cases ha : observe s = a
  · have hon := (whenOn s).mpr (Or.inl ha)
    have ha' : observe s = observe (liftPoint a false) := ha
    rw [hon, observe_toggle_congr ha', hAlong.flip, observe_liftPoint, ha, Equiv.swap_apply_left]
  · by_cases hz : observe s = z
    · have hon := (whenOn s).mpr (Or.inr hz)
      have hz' : observe s = observe (liftPoint z false) := hz
      rw [hon, observe_toggle_congr hz', hAlong.symm.flip, observe_liftPoint, hz, Equiv.swap_apply_right]
    · have hoff : test s = false := Bool.eq_false_iff.mpr (fun h => ((whenOn s).mp h).elim ha hz)
      rw [hoff, toggle_off, Equiv.swap_apply_of_ne_of_ne ha hz]

/-- Exchange the endpoints of an edge of the regular address cube in a
single prescribed flag fibre. -/
theorem implementsMacro_swap {a z : Address m l}
    (e : ProductEdge CubeEdge CubeEdge a z) (f : RepairPacking.Word b) :
    ImplementsMacro (Equiv.swap (a, f) (z, f)) := by
  rcases e with ⟨⟨i, hi, hrest⟩, ht⟩ | ⟨hd, i, hi, hrest⟩
  · apply implementsMacro_swap_lift _ _ (dataWire i) rfl (by simp [dataWire, borrowed])
    refine ⟨hi, fun j hj => ?_⟩
    rcases j with ((j | j) | u) | j
    · exact hrest j (fun he => hj (by subst j; rfl))
    · exact congrFun ht j
    · rfl
    · rfl
  · apply implementsMacro_swap_lift _ _ (tagWire i) rfl (by simp [tagWire, borrowed])
    refine ⟨hi, fun j hj => ?_⟩
    rcases j with ((j | j) | u) | j
    · exact congrFun hd j
    · exact hrest j (fun he => hj (by subst j; rfl))
    · rfl
    · rfl

private theorem observe_toggle_flag (i : Fin b) (v : Bool) (s : Bits (Wire m l b)) :
    observe (toggle (flagWire i) v s) = ((observe s).1, toggle i v (observe s).2) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      simp [observe, toggle, flagWire, dataWire]
    · funext j
      simp [observe, toggle, flagWire, tagWire]
  · funext j
    by_cases h : j = i <;> simp [observe, toggle, flagWire, h]

/-- Toggle flag `i` exactly at `a`, without reading any of the other flags. -/
theorem implementsMacro_flagToggle (a : Address m l) (i : Fin b) :
    ImplementsMacro (flagToggle a i) := by
  classical
  let C (j : Wire m l b) := j ≠ borrowed ∧ isFlag j = false
  let pattern := liftPoint (a, (RepairPacking.zero : RepairPacking.Word b)) false
  let test (s : Bits (Wire m l b)) := bit ((observe s).1 = a)
  have spec (s : Bits (Wire m l b)) : test s = true ↔ ∀ j, C j → s j = pattern j := by
    change bit ((observe s).1 = a) = true ↔ _
    rw [bit_iff]
    constructor
    · intro h j hj
      rcases j with ((k | k) | u) | k
      · exact congrFun (congrArg Prod.fst h) k
      · exact congrFun (congrArg Prod.snd h) k
      · cases u
        exact (hj.1 rfl).elim
      · simp [C, isFlag] at hj
    · intro h
      apply Prod.ext
      · exact funext fun j => h (dataWire j) (by simp [C, dataWire, borrowed, isFlag])
      · exact funext fun j => h (tagWire j) (by simp [C, tagWire, borrowed, isFlag])
  obtain ⟨p, hp⟩ := makeCell (flagWire i) borrowed C pattern test
    (by simp [flagWire, borrowed]) (by simp [C, isFlag, flagWire]) (by simp [C]) spec
  refine implementsMacro_cell hp (fun _ j hj _ hC => ?_) fun s => ?_
  · have hf : isFlag j = false := hC.2
    simp [hj] at hf
  · rw [hp.exactRun, observe_toggle_flag, flagToggle_apply]
    by_cases he : (observe s).1 = a <;> simp [test, he]

end RepairMulti

#print axioms RepairMulti.implementsMacro_refl
#print axioms RepairMulti.implementsMacro_swap
#print axioms RepairMulti.implementsMacro_flagToggle

import Cells
import Mathlib.Logic.Function.Basic

namespace Repair
open Function

/-- A layout can be embedded into a larger register. Unused wires include
the second reset flag during the first pass. -/
structure Layout (ι A K : Type) where
  map : A ⊕ Option K → ι
  inj : Injective map
  dirty : ι
  fresh : ∀ j, map j ≠ dirty

namespace Layout
variable {ι A K : Type} (L : Layout ι A K)
abbrev addr (i : A) := L.map (.inl i)
abbrev tag (j : Option K) := L.map (.inr j)
def readA (x : Bits ι) : Bits A := fun i => x (L.addr i)
def readW (x : Bits ι) : Bits (Option K) := fun j => x (L.tag j)
def read (x : Bits ι) := (L.readA x,L.readW x)
def outside (j : ι) : Prop := j ≠ L.dirty ∧ ∀ i, L.map i ≠ j
def quiet [DecidableEq ι] (p : Gates ι) : Prop :=
  ∀ j, L.outside j → Unread p j ∧ Passive p j ∧ ∀ x, run p x j = x j
def controls (C : (A ⊕ Option K) → Prop) (i : ι) : Prop :=
  ∃ j, C j ∧ L.map j = i

@[simp] theorem aa {a b : A} : L.addr a = L.addr b ↔ a = b := by
  simp [addr,L.inj.eq_iff]
@[simp] theorem ww {a b : Option K} : L.tag a = L.tag b ↔ a = b := by
  simp [tag,L.inj.eq_iff]
@[simp] theorem aw (a : A) (b : Option K) : L.addr a ≠ L.tag b := by
  simp [addr,tag,L.inj.eq_iff]
@[simp] theorem wa (a : A) (b : Option K) : L.tag b ≠ L.addr a := (L.aw _ _).symm
@[simp] theorem ad (a : A) : L.addr a ≠ L.dirty := L.fresh _
@[simp] theorem wd (b : Option K) : L.tag b ≠ L.dirty := L.fresh _
@[simp] theorem control_map (C) (i) : L.controls C (L.map i) ↔ C i := by
  simp [controls,L.inj.eq_iff]

variable [DecidableEq ι]
theorem quiet_append {p q} (h : L.quiet p) (k : L.quiet q) : L.quiet (p ++ q) := by
  intro j hj
  obtain ⟨a,c,b⟩ := h j hj
  obtain ⟨e,d,f⟩ := k j hj
  exact ⟨a.append e,c.append d, fun x => by rw [run_append,f,b]⟩

theorem switch [Finite ι] (t : A ⊕ Option K) (C : (A ⊕ Option K) → Prop)
    (v : Bits (A ⊕ Option K)) (test : Bits ι → Bool)
    (ct : ¬ C t) (spec : ∀ s, test s = true ↔ ∀ i, C i → s (L.map i) = v i) :
    ∃ p, Cell p (L.map t) L.dirty (L.controls C) test ∧ L.quiet p := by
  let z := Function.extend L.map v (fun _ => false)
  have zv (i) : z (L.map i) = v i := L.inj.extend_apply _ _ _
  have eq (s : Bits ι) : test s = true ↔ ∀ j, L.controls C j → s j = z j := by
    rw [spec]
    constructor
    · rintro h _ ⟨i,ci,rfl⟩
      rw [zv]; exact h i ci
    · intro h i ci
      rw [← zv i]
      exact h _ ⟨i,ci,rfl⟩
  obtain ⟨p,a⟩ := makeCell (L.map t) L.dirty (L.controls C) z test (L.fresh t)
    (mt (L.control_map _ _).mp ct) (fun ⟨j,_,e⟩ => L.fresh j e) eq
  refine ⟨p,a,?_⟩
  intro j hj
  have ne := (hj.2 t).symm
  exact ⟨a.omitCtrl j ne hj.1 (fun ⟨i,_,e⟩ => hj.2 i e),
    a.frame j ne hj.1, fun s => by simp only [a.exactRun,toggle_ne ne]⟩

theorem address_act [DecidableEq A] (i : A) (b : Bool) (s : Bits ι) :
    L.read (toggle (L.addr i) b s) = (toggle i b (L.readA s), L.readW s) := by
  apply Prod.ext
  · funext j; simp [read,readA,toggle]
  · funext j; simp [read,readW,toggle]

theorem tag_act [DecidableEq K] (i : Option K) (b : Bool) (s : Bits ι) :
    L.read (toggle (L.tag i) b s) = (L.readA s, toggle i b (L.readW s)) := by
  apply Prod.ext
  · funext j; simp [read,readA,toggle]
  · funext j; simp [read,readW,toggle]

end Layout
end Repair

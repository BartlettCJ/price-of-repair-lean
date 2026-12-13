import Std

/- Physical semantics. A step toggles a single wire controlled by zero, one or
two other wires. The chronological hit list can contain repetitions even at
a single cut. No special wire is exempt, including the borrowed wire. -/
namespace Repair

abbrev Bits (ι : Type) := ι → Bool

structure Gate (ι : Type) where
  target : ι
  controls : List ι
  arity : controls.length ≤ 2
  separate : target ∉ controls
  distinct : controls.Nodup

abbrev Gates (ι : Type) := List (Gate ι)
variable {ι : Type} [DecidableEq ι]

def toggle (t : ι) (b : Bool) (s : Bits ι) : Bits ι :=
  fun i => if i = t then Bool.xor (s i) b else s i

@[simp] theorem toggle_at (t : ι) (b : Bool) (s : Bits ι) :
    toggle t b s t = Bool.xor (s t) b := by simp [toggle]
@[simp] theorem toggle_ne {i t : ι} (h : i ≠ t) (b : Bool) (s : Bits ι) :
    toggle t b s i = s i := if_neg h

def act (g : Gate ι) (s : Bits ι) : Bits ι :=
  toggle g.target (g.controls.all s) s

def run : Gates ι → Bits ι → Bits ι
  | [], s => s
  | g::p, s => run p (act g s)

@[simp] theorem run_append (p q : Gates ι) (s : Bits ι) :
    run (p ++ q) s = run q (run p s) := by
  induction p generalizing s <;> simp_all [run]

inductive Trace : Gates ι → Bits ι → List ι → Bits ι → Prop where
  | done (s : Bits ι) : Trace [] s [] s
  | hit {p s l y} (i : ι) : Trace p (toggle i true s) l y → Trace p s (i::l) y
  | gate {p s l y} (g : Gate ι) : Trace p (act g s) l y → Trace (g::p) s l y

variable {p q : Gates ι} {s y : Bits ι} {l : List ι}

theorem clean (p : Gates ι) (s : Bits ι) : Trace p s [] (run p s) := by
  induction p generalizing s with
  | nil => exact .done _
  | cons g p ih => exact .gate g (ih _)

theorem Trace.clean_eq (tr : Trace p s [] y) : y = run p s := by
  induction p generalizing s with
  | nil => cases tr; rfl
  | cons g p ih => cases tr with | gate _ h => exact ih h

theorem Trace.join {m : Bits ι} {k : List ι} (a : Trace p s l m) (b : Trace q m k y) :
    Trace (p ++ q) s (l ++ k) y := by
  induction a with
  | done => exact b
  | hit i _ ih => exact .hit i (ih b)
  | gate g _ ih => exact .gate g (ih b)

theorem Trace.split (tr : Trace (p ++ q) s l y) :
    ∃ a b m, l = a ++ b ∧ Trace p s a m ∧ Trace q m b y := by
  induction l generalizing p s with
  | nil =>
    rw [tr.clean_eq, run_append]
    exact ⟨[], [], _, rfl, clean _ _, clean _ _⟩
  | cons i l ih =>
    induction p generalizing s with
    | nil => exact ⟨[], _, s, rfl, .done _, tr⟩
    | cons g p ip =>
      rw [List.cons_append] at tr
      cases tr with
      | hit _ h =>
        obtain ⟨a,b,m,he,ha,hb⟩ := ih (p := g::p) h
        exact ⟨i::a,b,m,congrArg (i :: ·) he,.hit i ha,hb⟩
      | gate _ h =>
        obtain ⟨a,b,m,he,ha,hb⟩ := ip h
        exact ⟨a,b,m,he,.gate g ha,hb⟩

theorem Trace.one (i : ι) (tr : Trace (p ++ q) s [i] y) :
    (∃ z, Trace p s [i] z ∧ y = run q z) ∨ Trace q (run p s) [i] y := by
  obtain ⟨a,b,m,he,ha,hb⟩ := tr.split
  cases a with
  | nil =>
    simp only [List.nil_append] at he
    subst b
    exact Or.inr (ha.clean_eq ▸ hb)
  | cons j a =>
    simp at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact Or.inl ⟨_,ha,hb.clean_eq⟩

def Passive (p : Gates ι) (i : ι) : Prop :=
  ∀ g ∈ p, g.target = i → g.controls = []

def Unread (p : Gates ι) (i : ι) : Prop :=
  ∀ g ∈ p, i ∉ g.controls

theorem Trace.passive (tr : Trace p s l y) {i : ι} (hp : Passive p i) (hl : i ∉ l)
    (z : Bits ι) (hz : s i = z i) : y i = run p z i := by
  induction tr generalizing z with
  | done => exact hz
  | hit j _ ih =>
    simp only [List.mem_cons,not_or] at hl
    obtain ⟨h,jh⟩ := hl
    exact ih hp jh z (by simp [h,hz])
  | gate g _ ih =>
    apply ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hl
    by_cases h : g.target = i
    · simp [act, hp g (by simp) h,h,hz]
    · simp [act,Ne.symm h,hz]

theorem Trace.unread (tr : Trace p s l y) (bad : ι → Prop)
    (hp : ∀ i, bad i → Unread p i) (hl : ∀ i ∈ l, bad i)
    (z : Bits ι) (hz : ∀ i, ¬ bad i → s i = z i) :
    ∀ i, ¬ bad i → y i = run p z i := by
  induction tr generalizing z with
  | done => exact hz
  | @hit p s l y j _ ih =>
    apply ih hp (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    intro a ha
    have h : a ≠ j := by rintro rfl; exact ha (hl a (by simp))
    simp [h,hz a ha]
  | @gate _ s _ _ g _ ih =>
    apply ih (fun a ha f hf => hp a ha f (List.mem_cons_of_mem _ hf)) hl
    intro i hi
    have eq : g.controls.all s = g.controls.all z := by
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true,List.all_eq_true]
      have h (j) (hj : j ∈ g.controls) := hz j (fun he => hp j he g (by simp) hj)
      exact ⟨fun f j hj => (h j hj).symm.trans (f j hj), fun f j hj => (h j hj).trans (f j hj)⟩
    simp [act, toggle, eq, hz i hi,run]
end Repair

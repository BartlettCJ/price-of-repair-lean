import SweepFrames

namespace Sweep
open Equiv FaultLayers
variable {m b K l Q r j k : ℕ} {a : Data m b} {s t : Frame Q}
  {p q : Point m b K l Q} {π ρ : Perm (Point m b K l Q)}

def level (a : Data m b) (r : ℕ) (s t : Frame Q) (j k : ℕ) : Set (Point m b K l Q) :=
  if k < j then region a r t k else region a r s k

theorem upI (d : Shift r s t) (v : a.Valid r) (h : k ≤ j) (hj : j ≤ r)
    (hp : p ∈ region a r s k) : p ∈ region a r s j := by
  induction j, h using Nat.le_induction with
  | base => exact hp
  | succ i _ ih => exact d.grade v hj (.inl rfl) (.inl rfl) id (ih (by omega)) (H.self _ _)

theorem upF (d : Shift r s t) (v : a.Valid r) (h : k ≤ j) (hj : j ≤ r)
    (hp : p ∈ region a r t k) : p ∈ region a r t j := by
  induction j, h using Nat.le_induction with
  | base => exact hp
  | succ i _ ih => exact d.grade v hj (.inr rfl) (.inr rfl) id (ih (by omega)) (H.self _ _)

theorem no_free (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r) (hk : k < j)
    (hp : p ∈ region a r t k) (h : H s.c p q) : q ∉ Free a r s t j :=
  fun hq => hq.2.1 (j-1) (by omega) p h.rev (upF d v (by omega) (by omega) hp)

theorem free_to_I (d : Shift r s t) (v : a.Valid r) (hj : j < k) (hk : k ≤ r)
    (hp : p ∈ Free a r s t j) : p ∈ region a r s k :=
  upI d v hj hk (hp.2.2 (by omega) p (H.self _ _))

def Local (a : Data m b) (r : ℕ) (s t : Frame Q) (j : ℕ) (π : Perm (Point m b K l Q)) : Prop :=
  ∀ x, x.1 ∈ a.G r → π x = x ∨ (π x ∈ Free a r s t j ∧ x ∈ Free a r s t j)

def Allowed (a : Data m b) (r : ℕ) (s t : Frame Q) (j : ℕ) (π : Perm (Point m b K l Q)) : Prop :=
  Local a r s t j π ∧ Local a r s t j π.symm

theorem Allowed.id : Allowed (K := K) (l := l) a r s t j 1 :=
  ⟨fun _ _ => .inl rfl,fun _ _ => .inl rfl⟩

theorem Local.mul (v : a.Valid r) (hj : j ≤ r) (f : Local a r s t j π) (g : Local a r s t j ρ) :
    Local a r s t j (π * ρ) := by
  intro x hx
  rw [Perm.mul_apply]
  rcases g x hx with h|⟨hy,h⟩
  · rw [h]; exact f x hx
  · right
    rcases f (ρ x) (v.up hj le_rfl hy.1) with d | d
    · exact ⟨d.symm ▸ hy,h⟩
    · exact ⟨d.1,h⟩

theorem Allowed.mul (v : a.Valid r) (hj : j ≤ r) (f : Allowed a r s t j π) (g : Allowed a r s t j ρ) :
    Allowed a r s t j (π * ρ) :=
  ⟨Local.mul v hj f.1 g.1,Local.mul v hj g.2 f.2⟩

theorem Local.fixed (f : Local a r s t j π) (hp : p.1 ∈ a.G r) (h : p ∉ Free a r s t j) :
    π p = p := (f p hp).resolve_right fun d => h d.2

theorem Local.high (d : Shift r s t) (v : a.Valid r) (f : Local a r s t j π) (h : j < k) (hk : k ≤ r)
    (hp : p ∈ region a r s k) : π p ∈ region a r s k := by
  rcases f p (v.up hk le_rfl (inG v hk hp)) with e|e
  · exact e.symm ▸ hp
  · exact free_to_I d v h hk e.1

theorem Local.low (d : Shift r s t) (v : a.Valid r) (f : Local a r s t j π) (hj : j ≤ r) (h : k < j)
    (hp : p ∈ region a r t k) : π p = p :=
  f.fixed (v.up (by omega : k ≤ r) le_rfl (inG v (by omega) hp))
    (no_free d v hj h hp (H.self _ _))

/-- The neighbourhood bound holds even with different admissible
permutations before and after a step within the current stage. -/
theorem cross (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r) (hπ : Allowed a r s t j π) (hρ : Allowed a r s t j ρ)
    (hk : k < r) (hp : p ∈ level a r s t j k) (he : H s.c (π p) q) :
    ρ.symm q ∈ level a r s t j (k+1) := by
  by_cases h : k < j
  · rw [level,if_pos h] at hp
    rw [Local.low d v hπ.1 hj h hp] at he
    have hq := d.grade v hk (.inr rfl) (.inr rfl) id hp he
    have hd := v.up (by omega : k+1 ≤ r) le_rfl (inG v hk hq)
    rw [hρ.2.fixed hd (no_free d v hj h hp he),level]
    split
    · exact hq
    · exact d.grade v hk (.inr rfl) (.inl rfl) (fun _ => d.live) hp he
  rw [level,if_neg h] at hp
  rw [level,if_neg (by omega : ¬ k+1 < j)]
  apply Local.high d v hρ.2 (by omega) hk
  have shift := d
  rcases hπ.1 p (v.up (by omega : k ≤ r) le_rfl (inG v (by omega) hp)) with fix|d
  · rw [fix] at he
    exact d.grade v hk (.inl rfl) (.inl rfl) id hp he
  · have n := d.1.2.2 (by omega) q he
    exact upI shift v (by omega) hk n

theorem travel (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r) (hπ : Allowed a r s t j π) (hρ : Allowed a r s t j ρ)
    {n : ℕ} (hk : k + n ≤ r) (hp : p ∈ level a r s t j k)
    (hw : Walk (H s.c) n (π p) q) (he : 0 < n ∨ π = ρ) :
    ρ.symm q ∈ level a r s t j (k+n) := by
  induction n generalizing q ρ with
  | zero =>
    cases hw
    have h : π = ρ := he.resolve_left (by omega)
    subst ρ
    simpa using hp
  | succ n ih =>
    cases hw with
    | @step _ _ y z h e =>
      have hy := ih hπ (by omega) h (Or.inr rfl)
      rw [← Nat.add_assoc]
      exact cross d v hj hπ hρ (by omega) hy (by simpa)

end Sweep

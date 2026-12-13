import MultiRouteSets
import FaultLayers

namespace RepairMulti.Layers
open RepairPacking Equiv FaultLayers

variable {m l b r : ℕ} {A : Layers m l b r} {j k : ℕ}
  {p q : Point m l b} {π ρ : Perm (Point m l b)}

theorem outer_mono (v : A.Valid) (hkj : k ≤ j) (hj : j ≤ r) : A.L k ⊆ A.L j := by
  induction j, hkj using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ i _ ih =>
    intro x hx
    exact v.stepL i hj (subset_neighbourhood (ih (by omega) hx))

theorem upI (v : A.Valid) (hkj : k ≤ j) (hj : j ≤ r) (hp : p ∈ A.I k) : p ∈ A.I j := by
  induction j, hkj using Nat.le_induction with
  | base => exact hp
  | succ i _ ih => exact A.near_I v hj (ih (by omega)) (H_refl _)

theorem upF (v : A.Valid) (hkj : k ≤ j) (hj : j ≤ r) (hp : p ∈ A.F k) : p ∈ A.F j := by
  induction j, hkj using Nat.le_induction with
  | base => exact hp
  | succ i _ ih => exact A.near_F v hj (ih (by omega)) (H_refl _)

theorem no_free (v : A.Valid) (hj : j ≤ r) (hk : k < j)
    (hp : p ∈ A.F k) (h : H p q) : q ∉ A.Free j := by
  intro hq
  apply hq.2.1 p _ h
  rw [Prev, if_neg (by omega : j ≠ 0)]
  exact upF v (by omega) (by omega) hp

theorem free_to_I (v : A.Valid) (hj : j < k) (hk : k ≤ r) (hp : p ∈ A.Free j) :
    p ∈ A.I k := by
  have h := hp.2.2 p (H_refl _)
  rw [Next,if_pos (by omega : j < r)] at h
  exact upI v hj hk h

def Local (A : Layers m l b r) (j : ℕ) (π : Perm (Point m l b)) : Prop :=
  ∀ x, x.1.1 ∈ A.L r → π x = x ∨ (π x ∈ A.Free j ∧ x ∈ A.Free j)

def Allowed (A : Layers m l b r) (j : ℕ) (π : Perm (Point m l b)) : Prop :=
  A.Local j π ∧ A.Local j π.symm

theorem Allowed.id : A.Allowed j 1 :=
  ⟨fun _ _ => .inl rfl,fun _ _ => .inl rfl⟩

theorem Local.mul (v : A.Valid) (hj : j ≤ r) (f : A.Local j π) (g : A.Local j ρ) :
    A.Local j (π * ρ) := by
  intro x hx
  rw [Perm.mul_apply]
  rcases g x hx with h|⟨hy,h⟩
  · rw [h]; exact f x hx
  · right
    rcases f (ρ x) (outer_mono v hj le_rfl hy.1) with d | d
    · exact ⟨d.symm ▸ hy,h⟩
    · exact ⟨d.1,h⟩

theorem Allowed.mul (v : A.Valid) (hj : j ≤ r) (f : A.Allowed j π) (g : A.Allowed j ρ) :
    A.Allowed j (π * ρ) :=
  ⟨Local.mul v hj f.1 g.1,Local.mul v hj g.2 f.2⟩

theorem Local.fixed (f : A.Local j π) (hp : p.1.1 ∈ A.L r) (h : p ∉ A.Free j) :
    π p = p := (f p hp).resolve_right fun d => h d.2

theorem Local.high (v : A.Valid) (f : A.Local j π) (h : j < k) (hk : k ≤ r)
    (hp : p ∈ A.I k) : π p ∈ A.I k := by
  rcases f p (outer_mono v hk le_rfl hp.1) with e|e
  · exact e.symm ▸ hp
  · exact free_to_I v h hk e.1

theorem Local.low (v : A.Valid) (f : A.Local j π) (hj : j ≤ r) (h : k < j)
    (hp : p ∈ A.F k) : π p = p :=
  f.fixed (outer_mono v (by omega : k ≤ r) le_rfl (v.K_L k (by omega) hp.1))
    (no_free v hj h hp (H_refl _))

/-- The neighbourhood bound holds even with different admissible
permutations before and after a step within the current stage. -/
theorem cross (v : A.Valid) (hj : j ≤ r) (hπ : A.Allowed j π) (hρ : A.Allowed j ρ)
    (hk : k < r) (hp : p ∈ A.Level j k) (he : H (π p) q) :
    ρ.symm q ∈ A.Level j (k+1) := by
  by_cases h : k < j
  · rw [Level,if_pos h] at hp
    rw [Local.low v hπ.1 hj h hp] at he
    have hq := A.near_F v hk hp he
    have hd := outer_mono v (by omega : k+1 ≤ r) le_rfl (v.K_L _ hk hq.1)
    rw [hρ.2.fixed hd (no_free v hj h hp he),Level]
    split
    · exact hq
    · exact A.near_F_to_I v hk hp he
  rw [Level,if_neg h] at hp
  rw [Level,if_neg (by omega : ¬ k+1 < j)]
  apply Local.high v hρ.2 (by omega) hk
  rcases hπ.1 p (outer_mono v (by omega : k ≤ r) le_rfl hp.1) with d|d
  · rw [d] at he
    exact A.near_I v hk hp he
  · have n := d.1.2.2 q he
    rw [Next,if_pos (by omega : j < r)] at n
    exact upI v (by omega) hk n

theorem travel (v : A.Valid) (hj : j ≤ r) (hπ : A.Allowed j π) (hρ : A.Allowed j ρ)
    {n : ℕ} (hk : k + n ≤ r) (hp : p ∈ A.Level j k)
    (hw : Walk H n (π p) q) (he : 0 < n ∨ π = ρ) :
    ρ.symm q ∈ A.Level j (k+n) := by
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
      exact cross v hj hπ hρ (by omega) hy (by simpa)

#print axioms travel
end RepairMulti.Layers

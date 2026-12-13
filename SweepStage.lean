import SweepGrade
import SweepPhysLayout

/-! Reachability under arbitrary interrupted prefixes. -/
namespace Sweep
open Repair RepairPacking FaultLayers Equiv
variable {m b K l Q r j k : ℕ} {M : Type}
  {src dst : Frame Q} {A : M → Data m b} {π σ : Perm (Point m b K l Q)}

structure Family (A : M → Data m b) (r : ℕ) : Prop where
  valid : ∀ i, (A i).Valid r
  disjoint : ∀ i t, i ≠ t → Disjoint ((A i).G r) ((A t).G r)

def Supported (A : M → Data m b) (r : ℕ) (src dst : Frame Q) (j : ℕ) (π : Perm (Point m b K l Q)) :=
  ∀ i, Allowed (A i) r src dst j π

theorem Family.supported (f : Family A r) (hj : j ≤ r) {i : M}
    (fix : ∀ z, z ∉ Free (A i) r src dst j → π z = z) : Supported A r src dst j π := by
  have aux (σ : Perm (Point m b K l Q)) (h : ∀ z, z ∉ Free (A i) r src dst j → σ z = z)
      (t : M) : Local (A t) r src dst j σ := by
    intro x hx
    by_cases he : x ∈ Free (A i) r src dst j
    · have eq : i = t := by
        by_contra hn
        exact Set.disjoint_left.mp (f.disjoint i t hn)
          ((f.valid i).up hj le_rfl he.1) hx
      subst t
      refine Or.inr ⟨?_,he⟩
      by_contra hn
      exact hn ((σ.injective (h (σ x) hn)).symm ▸ he)
    · exact Or.inl (h x he)
  exact fun t => ⟨aux π fix t,aux π.symm
    (fun z hz => by rw [Equiv.symm_apply_eq,fix z hz]) t⟩

/-- A compiled part of one stage can be entered after any admissible prefix.
For each message the moving level is transported by the prefix permutation. -/
def Executes (A : M → Data m b) (r : ℕ) (src dst : Frame Q) (j : ℕ) (π : Perm (Point m b K l Q)) : Prop :=
  Supported A r src dst j π ∧ ∃ code : Gates (Wire m b K l Q), ∀ i (ρ : Perm (Point m b K l Q)),
    Allowed (A i) r src dst j ρ → ∀ {k x y} {hits : List (Wire m b K l Q)}, k + hits.length ≤ r →
      ρ.symm (observe x) ∈ level (A i) r src dst j k → Trace code x hits y →
      (π * ρ).symm (observe y) ∈ level (A i) r src dst j (k + hits.length)

theorem executes_step (sh : Shift r src dst) (f : Family A r) (hj : j ≤ r) (ok : Supported A r src dst j π)
    (pr : Implements src.c π) : Executes (K := K) (l := l) A r src dst j π := by
  obtain ⟨code,h⟩ := pr
  refine ⟨ok,code,?_⟩
  intro i ρ hρ k x y hits hbound hx tr
  have v := f.valid i
  have a := Allowed.mul v hj (ok i) hρ
  rcases h tr with ideal | ⟨pos,prev⟩
  · obtain ⟨rfl,eq⟩ := ideal
    simp only [eq, List.length_nil,Nat.add_zero,Perm.mul_apply,Perm.mul_def,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    exact hx
  · exact travel sh v hj hρ a hbound hx (by simpa using prev) (Or.inl pos)

theorem Executes.mul (f : Family A r) (hj : j ≤ r) (p : Executes (K := K) (l := l) A r src dst j π)
    (s : Executes (K := K) (l := l) A r src dst j σ) : Executes (K := K) (l := l) A r src dst j (π * σ) := by
  obtain ⟨hp,c,u⟩ := p
  obtain ⟨hs,d,v⟩ := s
  refine ⟨fun i => Allowed.mul (f.valid i) hj (hp i) (hs i),d ++ c,?_⟩
  intro i ρ hρ k x y hits hbound hx tr
  obtain ⟨a,b,z,rfl,hd,hc⟩ := tr.split
  rw [List.length_append,← Nat.add_assoc] at hbound
  have mid := v i ρ hρ (k := k) (by omega) hx hd
  rw [mul_assoc,List.length_append,← Nat.add_assoc]
  exact u i _ (Allowed.mul (f.valid i) hj (hs i) hρ) hbound mid hc

theorem Family.batch [Finite M] (f : Family A r) (hj : j ≤ r)
    (id : Executes (K := K) (l := l) A r src dst j 1)
    (route : ∀ i, ∃ π, Executes (K := K) (l := l) A r src dst j π ∧ (∀ z, z ∉ Free (A i) r src dst j → π z = z) ∧
      Set.MapsTo π (region (A i) r src j) (region (A i) r dst j)) :
    ∃ π, Executes (K := K) (l := l) A r src dst j π ∧ ∀ i, Set.MapsTo π (region (A i) r src j) (region (A i) r dst j) := by
  classical
  letI := Fintype.ofFinite M
  have ind (s : Finset M) : ∃ π, Executes (K := K) (l := l) A r src dst j π ∧
      (∀ i ∈ s, Set.MapsTo π (region (A i) r src j) (region (A i) r dst j)) ∧
      ∀ i ∉ s, ∀ z ∈ region (A i) r src j, π z = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,id,by simp,fun _ _ _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨π,a,g,u⟩ := ih
      obtain ⟨σ,d,h,k⟩ := route i
      have away (t : M) (ne : t ≠ i) (z : Point m b K l Q) (hz : z.1 ∈ (A t).G j) : σ z = z :=
        h z fun p => Set.disjoint_left.mp (f.disjoint t i ne)
          ((f.valid t).up hj le_rfl hz) ((f.valid i).up hj le_rfl p.1)
      refine ⟨σ * π,Executes.mul f hj d a,?_,?_⟩
      · intro t ht z hz
        rw [Perm.mul_apply]
        rcases Finset.mem_insert.mp ht with he|he
        · subst t; rw [u i hi z hz]; exact k hz
        · have ne : t ≠ i := by rintro rfl; exact hi he
          have o := g t he hz
          rw [away t ne _ (inG (f.valid t) hj o)]
          exact o
      · intro t ht z hz
        simp only [Finset.mem_insert,not_or] at ht
        rw [Perm.mul_apply,u t ht.2 z hz,away t ht.1 z (inG (f.valid t) hj hz)]
  obtain ⟨π,a,g,_⟩ := ind Finset.univ
  exact ⟨π,a,fun i => g i (Finset.mem_univ i)⟩

def Transition (A : M → Data m b) (r : ℕ) (src dst : Frame Q) (j k : ℕ) (code : Gates (Wire m b K l Q)) : Prop :=
  ∀ i n x y (hits : List (Wire m b K l Q)), n + hits.length ≤ r → observe x ∈ level (A i) r src dst j n →
    Trace code x hits y → observe y ∈ level (A i) r src dst k (n + hits.length)

theorem Family.advance (sh : Shift r src dst) (f : Family A r) (hj : j ≤ r) (exec : Executes (K := K) (l := l) A r src dst j π)
    (place : ∀ i, Set.MapsTo π (region (A i) r src j) (region (A i) r dst j)) :
    ∃ code : Gates (Wire m b K l Q), Transition A r src dst j (j+1) code := by
  obtain ⟨h,code,next⟩ := exec
  refine ⟨code,?_⟩
  intro i n x y hits hbound hx tr
  have v := f.valid i
  have a : π.symm (observe y) ∈ level (A i) r src dst j (n + hits.length) :=
    by simpa using next i 1 Allowed.id hbound hx tr
  have he := (h i).1
  rcases Nat.lt_trichotomy (n + hits.length) j with low | mid | high
  · rw [level,if_pos low] at a
    rw [level,if_pos (by omega : n + hits.length < j+1)]
    have e := Local.low sh v he hj low a
    exact (e.symm.trans (π.apply_symm_apply _)) ▸ a
  · rw [mid,level,if_neg (by omega : ¬ j < j)] at a
    rw [mid,level,if_pos (Nat.lt_succ_self _)]
    simpa using place i a
  · rw [level,if_neg (by omega : ¬ n + hits.length < j)] at a
    rw [level,if_neg (by omega : ¬ n + hits.length < j+1)]
    simpa using Local.high sh v he high hbound a

theorem Transition.append {n : ℕ} {p q : Gates (Wire m b K l Q)}
    (a : Transition A r src dst j k p) (d : Transition A r src dst k n q) : Transition A r src dst j n (p ++ q) := by
  intro i u x y hits hbound hx h
  obtain ⟨v,w,z,rfl,hv,hw⟩ := h.split
  rw [List.length_append,← Nat.add_assoc] at hbound ⊢
  exact d i _ _ _ _ hbound (a i u x z v (by omega) hx hv) hw


def Pass (A : M → Data m b) (r : ℕ) (src dst : Frame Q) (code : Gates (Wire m b K l Q)) :=
  ∀ i n x y (hits : List (Wire m b K l Q)), n + hits.length ≤ r →
    observe x ∈ region (A i) r src n → Trace code x hits y →
    observe y ∈ region (A i) r dst (n+hits.length)

theorem Pass.append {last : Frame Q} {p q : Gates (Wire m b K l Q)}
    (a : Pass A r src dst p) (d : Pass A r dst last q) : Pass A r src last (p ++ q) := by
  intro i u x y hits hbound hx h
  obtain ⟨v,w,z,rfl,hv,hw⟩ := h.split
  rw [List.length_append,← Nat.add_assoc] at hbound ⊢
  exact d i _ _ _ _ hbound (a i u x z v (by omega) hx hv) hw

theorem pass_of_stages
    (stages : ∀ j ≤ r, ∃ code : Gates (Wire m b K l Q), Transition A r src dst j (j+1) code) :
    ∃ code : Gates (Wire m b K l Q), Pass A r src dst code := by
  have ind (j) (hj : j ≤ r) :
      ∃ code : Gates (Wire m b K l Q), Transition A r src dst 0 (j+1) code := by
    induction j with
    | zero => exact stages 0 hj
    | succ j ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := stages _ hj
      exact ⟨_,hp.append hq⟩
  obtain ⟨code,hcode⟩ := ind r le_rfl
  refine ⟨code,?_⟩
  intro i n x y hits hb hx tr
  have h := hcode i n x y hits hb (by simpa [level] using hx) tr
  simpa only [level, if_pos (show n + hits.length < r+1 by omega)] using h

end Sweep

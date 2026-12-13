import MultiGrade
import MultiPhysicalWalk
import Memory

namespace RepairMulti

open Repair RepairPacking FaultLayers Equiv Layers

variable {m l b r j k : ℕ} {M : Type}

structure Family (A : M → Layers m l b r) : Prop where
  valid : ∀ i, (A i).Valid
  initial : ∀ i, ((A i).L 0).Nonempty
  disjoint : ∀ i t, i ≠ t → Disjoint ((A i).L r) ((A t).L r)
  room : ∀ i, ∀ j ≤ r, ((A i).I j).ncard ≤ ((A i).F j).ncard

variable {A : M → Layers m l b r} {π σ : Perm (Point m l b)}

def Supported (A : M → Layers m l b r) (j : ℕ) (π : Perm (Point m l b)) :=
  ∀ i, (A i).Allowed j π

theorem Family.supported (f : Family A) (hj : j ≤ r) {i : M}
    (fix : ∀ z, z ∉ (A i).Free j → π z = z) : Supported A j π := by
  have aux (σ : Perm (Point m l b)) (h : ∀ z, z ∉ (A i).Free j → σ z = z)
      (t : M) : (A t).Local j σ := by
    intro x hx
    by_cases he : x ∈ (A i).Free j
    · have eq : i = t := by
        by_contra hn
        exact Finset.disjoint_left.mp (f.disjoint i t hn)
          (outer_mono (f.valid i) hj le_rfl he.1) hx
      subst t
      refine Or.inr ⟨?_,he⟩
      by_contra hn
      exact hn ((σ.injective (h (σ x) hn)).symm ▸ he)
    · exact Or.inl (h x he)
  exact fun t => ⟨aux π fix t,aux π.symm
    (fun z hz => by rw [Equiv.symm_apply_eq,fix z hz]) t⟩

/-- A compiled part of one stage can be entered after any admissible prefix.
For each message the moving level is transported by the prefix permutation. -/
def Executes (A : M → Layers m l b r) (j : ℕ) (π : Perm (Point m l b)) : Prop :=
  Supported A j π ∧ ∃ code : Gates (Wire m l b), ∀ i (ρ : Perm (Point m l b)),
    (A i).Allowed j ρ → ∀ {k x y} {hits : List (Wire m l b)}, k + hits.length ≤ r →
      ρ.symm (observe x) ∈ (A i).Level j k → Trace code x hits y →
      (π * ρ).symm (observe y) ∈ (A i).Level j (k + hits.length)

theorem executes_step (f : Family A) (hj : j ≤ r) (ok : Supported A j π)
    (pr : ∃ code : Gates (Wire m l b), ∀ {x y hits}, Trace code x hits y →
      Walk H hits.length (π (observe x)) (observe y) ∨
      (0 < hits.length ∧ Walk H hits.length (observe x) (observe y))) :
    Executes A j π := by
  obtain ⟨code,h⟩ := pr
  refine ⟨ok,code,?_⟩
  intro i ρ hρ k x y hits hbound hx tr
  have v := f.valid i
  have a := Allowed.mul v hj (ok i) hρ
  rcases h tr with ideal | ⟨pos,prev⟩
  · exact travel v hj a a hbound hx (by simpa using ideal) (Or.inr rfl)
  · exact travel v hj hρ a hbound hx (by simpa using prev) (Or.inl pos)

theorem Executes.mul (f : Family A) (hj : j ≤ r) (p : Executes A j π)
    (s : Executes A j σ) : Executes A j (π * σ) := by
  obtain ⟨hp,c,u⟩ := p
  obtain ⟨hs,d,v⟩ := s
  refine ⟨fun i => Allowed.mul (f.valid i) hj (hp i) (hs i),d ++ c,?_⟩
  intro i ρ hρ k x y hits hbound hx tr
  obtain ⟨a,b,z,rfl,hd,hc⟩ := tr.split
  rw [List.length_append,← Nat.add_assoc] at hbound
  have mid := v i ρ hρ (k := k) (by omega) hx hd
  rw [mul_assoc,List.length_append,← Nat.add_assoc]
  exact u i _ (Allowed.mul (f.valid i) hj (hs i) hρ) hbound mid hc

theorem Family.batch [Finite M] (f : Family A) (hj : j ≤ r)
    (id : Executes A j 1)
    (route : ∀ i, ∃ π, Executes A j π ∧ (∀ z, z ∉ (A i).Free j → π z = z) ∧
      Set.MapsTo π ((A i).I j) ((A i).F j)) :
    ∃ π, Executes A j π ∧ ∀ i, Set.MapsTo π ((A i).I j) ((A i).F j) := by
  classical
  letI := Fintype.ofFinite M
  have ind (s : Finset M) : ∃ π, Executes A j π ∧
      (∀ i ∈ s, Set.MapsTo π ((A i).I j) ((A i).F j)) ∧
      ∀ i ∉ s, ∀ z ∈ (A i).I j, π z = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,id,by simp,fun _ _ _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨π,a,g,u⟩ := ih
      obtain ⟨σ,d,h,k⟩ := route i
      have away (t : M) (ne : t ≠ i) (z : Point m l b) (hz : z.1.1 ∈ (A t).L j) : σ z = z :=
        h z fun p => Finset.disjoint_left.mp (f.disjoint t i ne)
          (outer_mono (f.valid t) hj le_rfl hz) (outer_mono (f.valid i) hj le_rfl p.1)
      refine ⟨σ * π,Executes.mul f hj d a,?_,?_⟩
      · intro t ht z hz
        rw [Perm.mul_apply]
        rcases Finset.mem_insert.mp ht with he|he
        · subst t; rw [u i hi z hz]; exact k hz
        · have ne : t ≠ i := by rintro rfl; exact hi he
          have o := g t he hz
          rw [away t ne _ ((f.valid t).K_L j hj o.1)]
          exact o
      · intro t ht z hz
        simp only [Finset.mem_insert,not_or] at ht
        rw [Perm.mul_apply,u t ht.2 z hz,away t ht.1 z hz.1]
  obtain ⟨π,a,g,_⟩ := ind Finset.univ
  exact ⟨π,a,fun i => g i (Finset.mem_univ i)⟩

def Transition (A : M → Layers m l b r) (j k : ℕ) (code : Gates (Wire m l b)) : Prop :=
  ∀ i n x y (hits : List (Wire m l b)), n + hits.length ≤ r → observe x ∈ (A i).Level j n →
    Trace code x hits y → observe y ∈ (A i).Level k (n + hits.length)

theorem Family.advance (f : Family A) (hj : j ≤ r) (exec : Executes A j π)
    (place : ∀ i, Set.MapsTo π ((A i).I j) ((A i).F j)) :
    ∃ code, Transition A j (j+1) code := by
  obtain ⟨h,code,next⟩ := exec
  refine ⟨code,?_⟩
  intro i n x y hits hbound hx tr
  have v := f.valid i
  have a : π.symm (observe y) ∈ (A i).Level j (n + hits.length) :=
    by simpa using next i 1 Allowed.id hbound hx tr
  have he := (h i).1
  rcases Nat.lt_trichotomy (n + hits.length) j with low | mid | high
  · rw [Level,if_pos low] at a
    rw [Level,if_pos (by omega : n + hits.length < j+1)]
    have e := Local.low v he hj low a
    exact (e.symm.trans (π.apply_symm_apply _)) ▸ a
  · rw [mid,Level,if_neg (by omega : ¬ j < j)] at a
    rw [mid,Level,if_pos (Nat.lt_succ_self _)]
    simpa using place i a
  · rw [Level,if_neg (by omega : ¬ n + hits.length < j)] at a
    rw [Level,if_neg (by omega : ¬ n + hits.length < j+1)]
    simpa using Local.high v he high hbound a

theorem Transition.append {n : ℕ} {p q : Gates (Wire m l b)}
    (a : Transition A j k p) (d : Transition A k n q) : Transition A j n (p ++ q) := by
  intro i u x y hits hbound hx h
  obtain ⟨v,w,z,rfl,hv,hw⟩ := h.split
  rw [List.length_append,← Nat.add_assoc] at hbound ⊢
  exact d i _ _ _ _ hbound (a i u x z v (by omega) hx hv) hw

theorem Family.storage (f : Family A)
    (stages : ∀ j ≤ r, ∃ code, Transition A j (j+1) code) :
    ∃ p, Repair.Stores (RepairMulti.Retained m l) (Fin b) M r (fun _ => p) := by
  have ind (j) (hj : j ≤ r) : ∃ code, Transition A 0 (j+1) code := by
    induction j with
    | zero => exact stages 0 hj
    | succ j ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := stages _ hj
      exact ⟨_,hp.append hq⟩
  obtain ⟨code,hcode⟩ := ind r le_rfl
  let S := fun i => {x : Bits (RepairMulti.Retained m l) |
    (fun a => x (.inl (.inl a))) ∈ (A i).L 0}
  refine ⟨code,Stores.ofFixed S ?_ ?_ ?_⟩
  · intro i
    obtain ⟨x,hx⟩ := f.initial i
    exact ⟨Sum.elim (Sum.elim x (fun _ => false)) (fun _ => false),hx⟩
  · intro i t ne
    exact Set.disjoint_left.mpr fun _ hi ht => Finset.disjoint_left.mp (f.disjoint i t ne)
      (outer_mono (f.valid i) (Nat.zero_le _) le_rfl hi)
      (outer_mono (f.valid t) (Nat.zero_le _) le_rfl ht)
  intro i x hx hits y hb h
  have hzero : observe (start (F := Fin b) x) ∈ (A i).Level 0 0 := by
    rw [Level,if_neg (by decide : ¬0 < 0)]
    exact ⟨hx,Or.inl (show weight (zero : Word b) ≤ 0 by simp [weight])⟩
  have final := hcode i 0 _ _ _ (by simpa using hb) hzero h
  rw [Nat.zero_add,Level,if_pos (by omega : hits.length < r+1)] at final
  have inc := (upF (f.valid i) hb le_rfl final).1
  rw [(f.valid i).base] at inc
  exact inc

#print axioms Family.storage
end RepairMulti

import OneFamily
import OneFixed
import Capacity

namespace Repair
open RepairOne RepairCircuits RepairPacking

def decompose (A B : Type) : Bits (A ⊕ B) ≃ Bits A × Bits B where
  toFun x := (fun i => x (.inl i), fun j => x (.inr j))
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

theorem decompose_step (A B : Type) :
    Layout.Respects (ProductEdge CubeEdge CubeEdge) (decompose A B) := by
  intro x y
  constructor
  · rintro ⟨(i|j),h,k⟩
    · exact Or.inl ⟨⟨i,h,fun l ne => k (.inl l) (by simp [ne])⟩,
        funext fun l => k (.inr l) (by simp)⟩
    · exact Or.inr ⟨funext fun l => k (.inl l) (by simp),
        ⟨j,h,fun l ne => k (.inr l) (by simp [ne])⟩⟩
  · rintro (⟨⟨i,h,k⟩,e⟩|⟨e,⟨j,h,k⟩⟩)
    · refine ⟨.inl i,h,?_⟩
      rintro (a|b) ne
      · exact k a (by simpa using ne)
      · exact congrFun e b
    · refine ⟨.inr j,h,?_⟩
      rintro (a|b) ne
      · exact congrFun e a
      · exact k b (by simpa using ne)

theorem store_of_feasible {A X : Type} [Fintype A] [Finite X] {k N : ℕ}
    (hk : 1 ≤ k) {r : Regions X (Tags (Fin k)) (Fin N)} {R : X → X → Prop}
    (e : Bits A ≃ X) (he : Layout.Respects R e) (f : r.Feasible R) :
    FixedStore (Fintype.card A + k + 4) 2 1 N := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨p,hp⟩ := f.circuit e he
  refine ⟨Retained A (Fin k),Bool,inferInstance,inferInstance,inferInstance,
    inferInstance,?_,?_,p,hp⟩
  · simp [Nat.card_eq_fintype_card,Retained]
    omega
  · simp [Nat.card_eq_fintype_card]

theorem finite_one_flip (m l k N s L : ℕ) (hk : 1 ≤ k)
    (hs : 0 < s) (hL : L < volume m (s - 1))
    (htrim : (N - 1) * (volume m (s + 6) * volume m s) ≤ L * 2 ^ m)
    (hI : volume m s * 2 ^ l * 2 ^ (k + 1) ≤
      (volume m (s - 1) - L) * (2 ^ l - 1) * 2 * (2 ^ (k + 1) - 2))
    (hII : (volume m (s + 1) + volume m s) * 2 ^ l * (2 ^ (k + 1) - 2) +
      4 * volume m (s + 2) * 2 ^ l + 2 * volume m (s - 1) * (2 ^ l - 1) * 2 ^ (k + 1) ≤
      4 * (volume m s - L) * 2 ^ l * 2 ^ (k + 1)) :
    FixedStore (m + l + k + 4) 2 1 N := by
  obtain ⟨r,f⟩ := exists_feasible_oneFlip m l k N s L hs hL htrim hI hII
  simpa using store_of_feasible hk (decompose (Fin m) (Fin l)) (decompose_step _ _) f

#print axioms finite_one_flip
end Repair

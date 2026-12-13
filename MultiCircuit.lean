import MultiRoute
import MultiStage
import MultiPhysical
import Capacity

namespace RepairMulti
open Repair RepairCircuits Equiv
variable {m l b r N : ℕ}

/-- Route each budget level, composing the physically compiled operations
before moving on to the next level. The result is a single gate list. -/
theorem Family.circuit {A : Fin N → Layers m l b r} (f : Family A) :
    FixedStore (m + (l + 1 + b)) b r N := by
  classical
  have stages : ∀ j ≤ r, ∃ code, Transition A j (j+1) code := by
    intro j hj
    have id : Executes A j 1 :=
      executes_step f hj (fun _ => Layers.Allowed.id) implementsMacro_refl
    apply Exists.elim (f.batch hj id ?_)
    · exact fun _ h => f.advance hj h.1 h.2
    intro i
    refine (A i).route (f.valid i) j hj (f.room i j hj) (Executes A j)
      id (Executes.mul f hj) ?_ ?_
    · rintro ⟨a,u⟩ ha ⟨z,v⟩ hz equalFlags edge
      change u = v at equalFlags
      subst v
      apply executes_step f hj _ (implementsMacro_swap edge u)
      apply f.supported hj (i := i)
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ ha))
        (fun h => hx (h.symm ▸ hz))
    · intro a h iFlag
      apply executes_step f hj _ (implementsMacro_flagToggle a iFlag)
      apply f.supported hj (i := i)
      rintro ⟨z,w⟩ hz
      have ne : z ≠ a := by rintro rfl; exact hz (h w)
      simp [flagToggle_apply,ne]
  obtain ⟨p,hp⟩ := f.storage stages
  refine ⟨RepairMulti.Retained m l, Fin b, inferInstance, inferInstance,
    inferInstance,inferInstance,?_,?_,p,hp⟩
  · simp [RepairMulti.Retained,Nat.card_eq_fintype_card]
    omega
  · simp [Nat.card_eq_fintype_card]

#print axioms Family.circuit
end RepairMulti

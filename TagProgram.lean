import TagFault

namespace Repair.Layout
open RepairCircuits Equiv

variable {ι A K : Type} [DecidableEq ι] (L : Layout ι A K)

structure Op (p : Gates ι) (π : Perm (Point A K)) : Prop where
  ideal : ∀ x, L.read (run p x) = π (L.read x)
  quiet : L.quiet p
  hit : ∀ {s u i}, Trace p s [i] u → Envelope CubeEdge rare (L.read s) (L.read u)

def verticalC (t : Option K) : A ⊕ Option K → Prop
  | .inl _ => True
  | .inr j => j ≠ t

def bridgeC (i : A) : A ⊕ Option K → Prop
  | .inl j => j ≠ i
  | .inr j => j ≠ none

variable [Finite ι] [DecidableEq A] [DecidableEq K] [DecidableEq (Bits A)] [DecidableEq (Tags K)]

omit [DecidableEq K] [DecidableEq (Bits A)] [DecidableEq (Tags K)] in
theorem makeTurn (i : A) :
    ∃ p, L.turnCell i p ∧ L.quiet p ∧ ∀ s, L.read (run p s) = turn i (L.read s) := by
  obtain ⟨p,c,q⟩ := L.switch (.inl i) tagLines (fun _ => false) (testZero L)
    (by simp [tagLines]) (by
      intro s; rw [testZero,bit_iff]
      constructor
      · intro h j hj
        cases j with
        | inl => contradiction
        | inr k => exact congrFun h k
      · intro h
        exact funext (fun j => h (.inr j) trivial))
  refine ⟨p,c,q,fun s => ?_⟩
  rw [c.exactRun]
  exact L.address_act _ _ _

omit [DecidableEq A] [DecidableEq (Bits A)] [DecidableEq (Tags K)] in
theorem makeLink {i : A} {a b : Bits A} (h : Along i a b) :
    ∃ q, L.tagCell none q ∧ L.quiet q ∧ ∀ s, L.read (run q s) = link a b (L.read s) := by
  let f := fun s => bit (PairAt a b (L.readA s) ∧ rare (L.readW s))
  obtain ⟨p,c,q⟩ := L.switch (.inr none) (bridgeC i) (Sum.elim a vacant) f
    (by simp [bridgeC]) (by
      intro s; simp only [f,bit_iff,h.pair,rare_iff]
      constructor
      · rintro ⟨he,hf⟩ (j|k) hj
        · exact he j hj
        · exact hf k hj
      · exact fun e => ⟨fun j hj => e (.inl j) hj, fun k hk => e (.inr k) hk⟩)
  refine ⟨p,⟨_,_,c⟩,q,fun s => ?_⟩
  rw [c.exactRun]
  exact L.tag_act _ _ _

theorem address_op {i : A} {a b : Bits A} (h : Along i a b) :
    ∃ p, L.Op p (Equiv.swap (a,vacant) (b,vacant) * Equiv.swap (a,marked) (b,marked)) := by
  obtain ⟨p,c,hp,rp⟩ := L.makeTurn i
  obtain ⟨q,d,hq,rq⟩ := L.makeLink h
  have e := L.quiet_append hp hq
  refine ⟨(p ++ q) ++ (p ++ q),?_,L.quiet_append e e,fun tr => addressEnvelope c d tr⟩
  intro x
  simp only [run_append,rp,rq]
  exact edge_action h _

theorem tag_op (a : Bits A) {j : Option K} {w v : Tags K} (h : Along j w v) :
    ∃ p, L.Op p (Equiv.swap (a,w) (a,v)) := by
  let f := fun s => bit (L.readA s = a ∧ PairAt w v (L.readW s))
  obtain ⟨p,c,q⟩ := L.switch (.inr j) (verticalC j) (Sum.elim a w) f
    (by simp [verticalC]) (by
      intro s; simp only [f,bit_iff,h.pair]
      constructor
      · rintro ⟨he,hf⟩ (i|k) hi
        · exact congrFun he i
        · exact hf k hi
      · exact fun e => ⟨funext (fun i => e (.inl i) trivial),fun k hk => e (.inr k) hk⟩)
  have pt : L.tagCell j p := ⟨_,_,c⟩
  refine ⟨p,?_,q,fun tr => Or.inl (tagClose pt tr)⟩
  intro s
  rw [c.exactRun]
  change L.read (toggle (L.tag j) _ _) = _
  rw [L.tag_act]
  have hwv := h.ne
  by_cases e : L.readA s = a
  · by_cases hw : L.readW s = w
    · simp [read,f,e,hw,PairAt,h.flip,Equiv.swap_apply_def]
    by_cases hv : L.readW s = v
    · simp [read,f,e,hv,PairAt,h.symm.flip,hwv.symm,Equiv.swap_apply_def]
    · simp [read,f,e,hv,hw,PairAt,Equiv.swap_apply_def]
  · simp [read,f,e,Equiv.swap_apply_def]

#print axioms address_op
#print axioms tag_op

end Repair.Layout

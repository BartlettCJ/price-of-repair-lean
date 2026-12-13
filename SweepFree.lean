import SweepFrames

/-! The moves used by a stage. A loss must leave through the left edge of
the special band, the right input layer, or the final transfer. -/
namespace Sweep
open RepairPacking RepairMulti
variable {m b k l q r j : ℕ} {a : Data m b} {s t : Frame q}

/-- Only these new places are used. Each advancing group supplies one layer. -/
def Dst (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ) : Set (Point m b k l q) :=
  {x | x.1 ∈ a.F j ∧ 8*j ≤ weight x.2.2.1 ∧ t.p x.2.2.2 = s.p x.2.2.2 + 1 ∧
     weight x.2.1 + A r j = s.p x.2.2.2 + 1}

def Lost (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ) : Set (Point m b k l q) :=
  region a r s j \ region a r t j

def RightEnd (a : Data m b) (r : ℕ) (s : Frame q) (j : ℕ) (u : Addr m b) (w : ℕ) :=
  u ∈ a.I j ∧ w = s.c + A r j ∧ w ≤ s.U + 2*j

def BandEnd (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ)
    (u : Addr m b) (w z : ℕ) (g : Word q) :=
  u ∈ a.G j ∧ z < 8*j ∧ s.p g ≤ w + B r j ∧ w ≤ s.c + B r j ∧
    (t.live → w + B r j = s.p g) ∧ (u ∈ a.F j → s.p g ≤ w + A r j)

theorem lost_cases (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    {x : Point m b k l q} (h : x ∈ Lost a r s t j) :
    (t.live ∧ 8*j ≤ weight x.2.2.1 ∧ RightEnd a r s j x.1 (weight x.2.1)) ∨
    BandEnd a r s t j x.1 (weight x.2.1) (weight x.2.2.1) x.2.2.2 := by
  have adv := d.advance x.2.2.2
  have slow := d.slow x.2.2.2
  have hh := d.high x.2.2.2
  have low := d.low x.2.2.2
  have hL := d.sameL
  have hU := d.sameU
  have hc := d.cnext
  obtain ⟨h,hn⟩ := h
  rcases h with ⟨l₁,l₂,f⟩|⟨_,i₁,i₂,i⟩|⟨_,y,g₁,g₂,g⟩
  · exact (hn (.inl ⟨by omega,by omega,f⟩)).elim
  · have live : t.live := by by_contra h; have := d.stop h; omega
    have eq : weight x.2.1 = s.c + A r j := by
      by_contra h
      exact hn (.inr (.inl ⟨live,by omega,by omega,i⟩))
    refine .inl ⟨live,?_,i,eq,i₂⟩
    by_contra h
    have ab : 8 ≤ A r j ∧ A r j ≤ B r j := by unfold B A; omega
    exact hn (.inr (.inr ⟨live,by omega,by omega,by omega,v.subI j hj i⟩))
  · refine .inr ⟨g,y,g₁,g₂,?_,?_⟩
    · intro live
      apply le_antisymm _ g₁
      by_contra! h
      have p : t.p x.2.2.2 ≤ weight x.2.1 + B r j := le_trans slow h
      exact hn (.inr (.inr ⟨live,y,p,by omega,g⟩))
    · intro f
      have bb : B r j ≤ B r r := by unfold B; omega
      apply le_of_not_gt
      intro h
      exact hn (.inl ⟨by omega,le_trans h.le adv,f⟩)

theorem dst_mem (d : Shift r s t) (hj : j ≤ r)
    {x : Point m b k l q} (h : x ∈ Dst a r s t j) :
    x ∈ region a r t j \ region a r s j := by
  obtain ⟨hf,hy,hp,hw⟩ := h
  have hh := d.high x.2.2.2
  have hl := d.low x.2.2.2
  have hL := d.sameL
  have ha : 8 ≤ A r j ∧ A r j ≤ B r r := by unfold B A; omega
  refine ⟨.inl ⟨by omega,by omega,hf⟩,?_⟩
  rintro (⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h,_⟩) <;> omega

/-- A sufficient condition for an intermediate tag on a route. -/
structure Safe (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ)
    (u : Addr m b) (w y : ℕ) (z : Word q) : Prop where
  data : u ∈ a.G j
  left : s.p z ≤ w + B r j
  right : w ≤ s.c + B r j
  below : u ∈ a.F j → s.p z ≤ w + A r j
  past : t.live → w ≤ s.c + A r j
  bypass : t.live → 8*j ≤ y ∨ w + B r j ≤ s.p z
  above : y ≤ 8*j+5 ∨ RightEnd a r s j u w ∨ (u ∈ a.F j ∧ w + A r j = s.p z + 1)

theorem Safe.free (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    {x : Point m b k l q}
    (safe : Safe a r s t j x.1 (weight x.2.1) (weight x.2.2.1) x.2.2.2) :
    x ∈ Free a r s t j := by
  obtain ⟨hg,hl,hr,hf,hi,hb,ha⟩ := safe
  have high := d.high x.2.2.2
  refine ⟨hg,?_,?_⟩
  · intro i he p hp
    have hδ := d.drift p.2.2.2 x.2.2.2
    have hδ' := d.drift x.2.2.2 p.2.2.2
    have he₁ := d.slow p.2.2.2
    have he₂ := d.advance p.2.2.2
    have hc := d.cnext
    have hh := d.high p.2.2.2
    obtain ⟨vl,vr,yl,yr,ad⟩ := hp
    have aa : A r i = A r j + 8 := by unfold A; omega
    have bb : B r i + 8 = B r j := by unfold B; omega
    rintro (⟨_,pf,f⟩|⟨ht,pi,_⟩|⟨ht,py,pg,_⟩)
    · have near : addrDist p.1 x.1 ≤ 1 := by
        rw [show addrDist p.1 x.1 = addrDist x.1 p.1 from by
          unfold addrDist; rw [dist_comm p.1.1,dist_comm p.1.2]]
        omega
      have nxt := v.stepF i (by omega) _ f _ near
      rw [he] at nxt
      have := hf nxt
      omega
    · have := hi ht; omega
    · have := hb ht; omega
  · intro hj' p hp
    have hδ := d.drift p.2.2.2 x.2.2.2
    have hδ' := d.drift x.2.2.2 p.2.2.2
    obtain ⟨vl,vr,yl,yr,ad⟩ := hp
    have aa : A r j = A r (j+1) + 8 := by unfold A; omega
    rcases ha with hy | ⟨hdata,hw,ht⟩ | ⟨hdata,hw⟩
    · have bb : B r j + 8 = B r (j+1) := by unfold B; omega
      exact .inr (.inr ⟨d.live,by omega,by omega,by omega,v.stepG j hj' _ hg _ (by omega)⟩)
    · exact .inr (.inl ⟨d.live,by omega,by omega,v.stepI j hj' _ hdata _ (by omega)⟩)
    · have ll := d.low x.2.2.2
      have ab : A r j ≤ B r r := by unfold B A; omega
      exact .inl ⟨by omega,by omega,v.stepF j hj' _ hdata _ (by omega)⟩

end Sweep

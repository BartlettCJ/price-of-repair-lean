import SweepFree
namespace Sweep
open RepairPacking RepairCircuits RepairMulti Relation Equiv

variable {m b k l q r j : ℕ} {a : Data m b} {s t : Frame q}

def strip (n lo hi : ℕ) : Set (Word n) := {x | lo ≤ weight x ∧ weight x ≤ hi}

theorem strip_connected {n lo hi : ℕ} (hlt : lo < hi) (hb : hi ≤ n)
    {x y : Word n} (hx : x ∈ strip n lo hi) (hy : y ∈ strip n lo hi) :
    CubeWithin (strip n lo hi) x y := by
  obtain ⟨u, hu⟩ := weight_word_exists lo (by omega : lo ≤ n)
  have go (z : Word n) (hz : z ∈ strip n lo hi) :
      CubeWithin (strip n lo hi) u z := by
    obtain ⟨ha,hc⟩ := hz
    induction h : weight z using Nat.strong_induction_on generalizing z with
    | h w ih =>
      by_cases small : w ≤ lo+1
      · exact ReflTransGen.mono (fun _ _ e => ⟨⟨e.1.1,le_trans e.1.2 hlt⟩,
          ⟨e.2.1.1,le_trans e.2.1.2 hlt⟩,e.2.2⟩)
          (band_connected lo (a := u) (b := z) ⟨hu.ge,by omega⟩ ⟨ha,by omega⟩)
      obtain ⟨v,hv⟩ := weight_word_exists (w-1) (by omega : w-1 ≤ n)
      refine (ih (w-1) (by omega) v (by omega) (by omega) hv).trans ?_
      have bound : ∀ p : Word n, w-1 ≤ weight p ∧ weight p ≤ w-1+1 → p ∈ strip n lo hi :=
        fun p hp => ⟨by omega,by omega⟩
      exact ReflTransGen.mono (fun _ _ e => ⟨bound _ e.1,bound _ e.2.1,e.2.2⟩)
        (band_connected (w-1) (a := v) (b := z) ⟨hv.ge,by omega⟩ ⟨by omega,by omega⟩)
  exact (go x hx).symm.trans (go y hy)

def Ends (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ) : Set (Point m b k l q) :=
  Lost a r s t j ∪ Dst a r s t j

theorem end_lane (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (hl : 8*r+12 ≤ l) {x : Point m b k l q} (h : x ∈ Ends a r s t j) :
    ∃ lo hi, lo < hi ∧ hi ≤ l ∧ x.2.2.1 ∈ strip l lo hi ∧ lo ≤ 8*j+4 ∧ 8*j+5 ≤ hi ∧
      ∀ y ∈ strip l lo hi, Safe a r s t j x.1 (weight x.2.1) (weight y) x.2.2.2 := by
  have high := d.high x.2.2.2
  have ab : 8 ≤ A r j ∧ A r j ≤ B r j := by unfold B A; omega
  have yl : weight x.2.2.1 ≤ l := by
    unfold weight dist
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  rcases h with h|h
  · rcases lost_cases d v hj h with ⟨ht,hy,u,hw,hu⟩|⟨u,hy,ll,rr,he,hf⟩
    · refine ⟨8*j,l,by omega,le_rfl,⟨hy,yl⟩,by omega,by omega,?_⟩
      intro y gy
      exact ⟨v.subI j hj u,by omega,by omega,fun _ => by omega,fun _ => hw.le,
        fun _ => .inl gy.1,.inr (.inl ⟨u,hw,hu⟩)⟩
    · refine ⟨0,8*j+5,by omega,by omega,⟨Nat.zero_le _,by omega⟩,by omega,le_rfl,?_⟩
      intro y gy
      exact ⟨u,ll,rr,hf,fun h => by have := he h; omega,fun h => .inr (he h).le,.inl gy.2⟩
  · obtain ⟨u,hy,_,hw⟩ := h
    refine ⟨8*j,l,by omega,le_rfl,⟨hy,yl⟩,by omega,by omega,?_⟩
    intro y gy
    exact ⟨v.subF j hj u,by omega,by omega,fun _ => by omega,fun _ => by omega,
      fun _ => .inl gy.1,.inr (.inr ⟨u,hw⟩)⟩

theorem safe_center (d : Shift r s t) (hj : j ≤ r) {u : Addr m b} (hg : u ∈ a.G j)
    {x : Word k} {y : Word l} (z : Word q)
    (hx : s.c ≤ weight x ∧ weight x ≤ s.c+1) (hy : 8*j+4 ≤ weight y ∧ weight y ≤ 8*j+5) :
    Safe a r s t j u (weight x) (weight y) z := by
  have hh := d.high z
  have ab : 8 ≤ A r j ∧ A r j ≤ B r j := by unfold B A; omega
  exact ⟨hg,by omega,by omega,fun _ => by omega,fun _ => by omega,
    fun _ => .inl (by omega),.inl hy.2⟩

theorem safe_bridge (d : Shift r s t) (hj : j ≤ r) {u : Addr m b} {w y : ℕ} {z : Word q}
    (hy : 8*j+4 ≤ y ∧ y ≤ 8*j+5) (h : Safe a r s t j u w y z)
    {n : ℕ} (hn : min w s.c ≤ n ∧ n ≤ max w (s.c+1)) :
    Safe a r s t j u n y z := by
  have hh := d.high z
  have ab : 8 ≤ A r j ∧ A r j ≤ B r j := by unfold B A; omega
  obtain ⟨g,left,right,below,past,_,_⟩ := h
  exact ⟨g,by omega,by omega,fun f => by have := below f; omega,
    fun h => by have := past h; omega,fun _ => .inl (by omega),.inl hy.2⟩

variable {Can : Perm (Point m b k l q) → Prop}

def Link (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ)
    (Can : Perm (Point m b k l q) → Prop) (x y : Point m b k l q) : Prop :=
  x ∈ Free a r s t j ∧ y ∈ Free a r s t j ∧ Can (swap x y)

theorem path_to_center (d : Shift r s t) (v : a.Valid r) (hj : j ≤ r)
    (hl : 8*r+12 ≤ l) (hc : s.c+1 ≤ k)
    (step : ∀ (u : Addr m b) (p p' : Tag k l q),
      (u,p) ∈ Free a r s t j → (u,p') ∈ Free a r s t j → TagEdge p p' → Can (swap (u,p) (u,p')))
    {x : Point m b k l q} (h : x ∈ Ends a r s t j)
    {vc : Word k} {yc : Word l} (zc : Word q) (hv : weight vc = s.c)
    (hy : 8*j+4 ≤ weight yc ∧ weight yc ≤ 8*j+5) :
    x ∈ Free a r s t j ∧ ReflTransGen (Link a r s t j Can) x (x.1,vc,yc,zc) := by
  obtain ⟨lo,hi,hlt,hi',hx,hlc,hch,hs⟩ := end_lane d v hj hl h
  have yc' : yc ∈ strip l lo hi := ⟨by omega,by omega⟩
  have f1 (y) (h : y ∈ strip l lo hi) :
      (x.1,x.2.1,y,x.2.2.2) ∈ Free a r s t j := Safe.free d v hj (hs y h)
  have e1 : ReflTransGen (Link a r s t j Can) x (x.1,x.2.1,yc,x.2.2.2) :=
    ReflTransGen.lift (fun y => (x.1,x.2.1,y,x.2.2.2)) (fun y z e =>
      ⟨f1 y e.1,f1 z e.2.1,step _ _ _ (f1 y e.1) (f1 z e.2.1) (.inr ⟨rfl,.inl ⟨e.2.2,rfl⟩⟩)⟩)
      (strip_connected hlt hi' hx yc')
  have wk : weight x.2.1 ≤ k := by
    unfold weight dist
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  let low := min (weight x.2.1) s.c
  let high := max (weight x.2.1) (s.c+1)
  have f2 (w) (h : w ∈ strip k low high) :
      (x.1,w,yc,x.2.2.2) ∈ Free a r s t j :=
    Safe.free d v hj (safe_bridge d hj hy (hs yc yc') h)
  have e2 : ReflTransGen (Link a r s t j Can) (x.1,x.2.1,yc,x.2.2.2) (x.1,vc,yc,x.2.2.2) :=
    ReflTransGen.lift (fun w => (x.1,w,yc,x.2.2.2)) (fun w w' e =>
      ⟨f2 w e.1,f2 w' e.2.1,step _ _ _ (f2 w e.1) (f2 w' e.2.1) (.inl ⟨e.2.2,rfl⟩)⟩)
      (strip_connected (lo := low) (hi := high) (x := x.2.1) (y := vc)
        (by unfold low high; omega) (by unfold high; omega)
        ⟨min_le_left _ _,le_max_left _ _⟩ ⟨by unfold low; omega,by unfold high; omega⟩)
  have f3 (z : Word q) : (x.1,vc,yc,z) ∈ Free a r s t j :=
    Safe.free d v hj (safe_center d hj (hs yc yc').data z (x := vc) ⟨hv.ge,by omega⟩ hy)
  refine ⟨f1 _ hx,e1.trans (e2.trans ?_)⟩
  exact ReflTransGen.lift (fun z => (x.1,vc,yc,z)) (fun z z' e =>
    ⟨f3 z,f3 z',step _ _ _ (f3 z) (f3 z') (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)⟩) (cube_connected _ _)

end Sweep

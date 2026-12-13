import SweepBase

/-! Tag windows. The special band overlaps the ordinary input and output
sets. Writing these as a union avoids cutting the band at the top. -/
namespace Sweep
open RepairPacking RepairMulti

variable {m b k l q r j : ℕ}

theorem addr_zero (a : Addr m b) : addrDist a a = 0 := by simp [addrDist]
theorem H.self (c : ℕ) (x : Point m b k l q) : H c x x :=
  ⟨by omega, by omega, by omega, by omega, .inl (by rw [addr_zero]; decide)⟩
theorem H.rev {x y : Point m b k l q} {c : ℕ} (h : H c x y) : H c y x := by
  have he : addrDist y.1 x.1 = addrDist x.1 y.1 := by
    unfold addrDist
    rw [dist_comm y.1.1, dist_comm y.1.2]
  refine ⟨h.vr,h.vl,h.yr,h.yl,?_⟩
  rw [he]
  exact h.ad.imp_right fun t => ⟨t.2.1,t.1,t.2.2⟩

theorem Data.Valid.up {a : Data m b} (v : a.Valid r) {i : ℕ} (h : i ≤ j) (hj : j ≤ r) :
    a.G i ⊆ a.G j := by
  induction j, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih =>
    intro x hx
    exact v.stepG j hj x (ih (by omega) hx) x (by rw [addr_zero]; decide)

structure Frame (q : ℕ) where
  L : ℕ
  U : ℕ
  c : ℕ
  p : Word q → ℕ
  live : Prop

def region (a : Data m b) (r : ℕ) (s : Frame q) (j : ℕ) : Set (Point m b k l q) :=
  {x | (s.L + 2*(r-j) ≤ weight x.2.1 ∧ weight x.2.1 + A r j ≤ s.p x.2.2.2 ∧ x.1 ∈ a.F j)
     ∨ (s.live ∧ s.c + A r j ≤ weight x.2.1 ∧ weight x.2.1 ≤ s.U + 2*j ∧ x.1 ∈ a.I j)
     ∨ (s.live ∧ weight x.2.2.1 < 8*j ∧ s.p x.2.2.2 ≤ weight x.2.1 + B r j ∧
        weight x.2.1 ≤ s.c + B r j ∧ x.1 ∈ a.G j)}

structure Shift (r : ℕ) (s t : Frame q) : Prop where
  live : s.live
  cnext : t.c = s.c+1
  sameL : t.L = s.L
  sameU : t.U = s.U
  drift : ∀ z z', s.p z ≤ s.p z' + 1
  low : ∀ z, s.L + 2*r + B r r ≤ s.p z
  high : ∀ z, s.p z ≤ s.c
  advance : ∀ z, s.p z ≤ t.p z
  slow : ∀ z, t.p z ≤ s.p z + 1
  stop : ¬t.live → s.U + 2*r < s.c
  final : ¬t.live → ∀ z, t.p z = s.p z + 1

variable {s t : Frame q} {a : Data m b}

theorem inG (v : a.Valid r) (hj : j ≤ r) {x : Point m b k l q}
    (h : x ∈ region a r s j) : x.1 ∈ a.G j := by
  rcases h with h|h|h
  · exact v.subF j hj h.2.2
  · exact v.subI j hj h.2.2.2
  · exact h.2.2.2.2

theorem Shift.grade (d : Shift r s t) (v : a.Valid r) (hj : j < r)
    {u u' : Frame q} (hu : u = s ∨ u = t) (hu' : u' = s ∨ u' = t)
    (hh : u.live → u'.live)
    {x y : Point m b k l q} (hx : x ∈ region a r u j) (e : H s.c x y) :
    y ∈ region a r u' (j+1) := by
  have h1 : u.L = s.L ∧ u.U = s.U ∧ s.c ≤ u.c ∧ u.c ≤ s.c+1 ∧
      s.p x.2.2.2 ≤ u.p x.2.2.2 ∧ u.p x.2.2.2 ≤ s.p x.2.2.2 + 1 := by
    rcases hu with rfl|rfl
    · exact ⟨rfl,rfl,le_rfl,by omega,le_rfl,by omega⟩
    · exact ⟨d.sameL,d.sameU,by rw [d.cnext]; omega,d.cnext.le,d.advance _,d.slow _⟩
  have h2 : u'.L = s.L ∧ u'.U = s.U ∧ s.c ≤ u'.c ∧ u'.c ≤ s.c+1 ∧
      s.p y.2.2.2 ≤ u'.p y.2.2.2 ∧ u'.p y.2.2.2 ≤ s.p y.2.2.2 + 1 := by
    rcases hu' with rfl|rfl
    · exact ⟨rfl,rfl,le_rfl,by omega,le_rfl,by omega⟩
    · exact ⟨d.sameL,d.sameU,by rw [d.cnext]; omega,d.cnext.le,d.advance _,d.slow _⟩
  have dd := d.drift x.2.2.2 y.2.2.2
  have dd' := d.drift y.2.2.2 x.2.2.2
  have hi := d.high x.2.2.2
  obtain ⟨vl,vr,yl,yr,ad⟩ := e
  rcases hx with ⟨h,hw,hx⟩|⟨hs,hw,h,hx⟩|⟨hs,hz,hw,h,hx⟩
  · unfold A at hw
    refine .inl ⟨by omega, ?_, v.stepF j hj _ hx _ (by omega)⟩
    unfold A; omega
  · unfold A at hw
    refine .inr (.inl ⟨hh hs, ?_, by omega, v.stepI j hj _ hx _ (by omega)⟩)
    unfold A; omega
  · unfold B at hw h
    refine .inr (.inr ⟨hh hs, by omega, ?_, ?_, v.stepG j hj _ hx _ (by omega)⟩)
    all_goals unfold B; omega

def Free (a : Data m b) (r : ℕ) (s t : Frame q) (j : ℕ) : Set (Point m b k l q) :=
  {x | x.1 ∈ a.G j ∧
    (∀ i, i+1 = j → ∀ y, H s.c x y → y ∉ region a r t i) ∧
    (j < r → ∀ y, H s.c x y → y ∈ region a r s (j+1))}

end Sweep

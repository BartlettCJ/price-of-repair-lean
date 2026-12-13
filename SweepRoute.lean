import SweepPaths
import SweepPhys
import SweepStage

/-! Individual address exchanges are synthesized at the centre of the band.
The two spare tags make it possible to cancel the unwanted simultaneous swap. -/
namespace Sweep
open RepairPacking RepairCircuits RepairMulti Relation Equiv

variable {m b k l q r j : ℕ} {s t : Frame q} {M : Type} {d : M → Data m b}

private theorem isolate {α : Type} [DecidableEq α] {Can : Perm α → Prop}
    (mul : ∀ {p q}, Can p → Can q → Can (p*q)) {a b c e w : α}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwe : w ≠ e)
    (p : Can (swap a b * swap c e)) (p' : Can (swap c e * swap a b)) (h : Can (swap a w)) :
    Can (swap a b) := by
  let P := swap a b * swap c e
  have pinv : Can P⁻¹ := by simpa only [P,mul_inv_rev,swap_inv] using p'
  have pa : P a = b := by
    unfold P
    rw [ Perm.mul_apply, swap_apply_of_ne_of_ne hac hae,swap_apply_left]
  have pw : P w = w := by
    simp only [P,Perm.mul_apply,swap_apply_of_ne_of_ne hwc hwe,swap_apply_of_ne_of_ne hwa hwb]
  have cross : Can (swap b w) := by
    rw [← pa,← pw,swap_apply_apply]
    exact mul (mul p h) pinv
  let J := swap a w
  have wa : J w = a := swap_apply_right _ _
  have wb : J b = b := swap_apply_of_ne_of_ne hab.symm hwb.symm
  rw [swap_comm,← wb,← wa,swap_apply_apply]
  exact mul (mul h cross) h

theorem route (sh : Shift r s t) (f : Family d r) (hj : j ≤ r)
    (hl : 8*r+12 ≤ l) (hq : 1 ≤ q) (hc : s.c+1 ≤ k) (i : M)
    (hvol : (Lost (k := k) (l := l) (d i) r s t j).ncard ≤
      (Dst (k := k) (l := l) (d i) r s t j).ncard) :
    ∃ π, Executes (K := k) (l := l) d r s t j π ∧
      (∀ z, z ∉ Free (d i) r s t j → π z = z) ∧
      Set.MapsTo π (region (d i) r s j) (region (d i) r t j) := by
  classical
  let Can := Executes (K := k) (l := l) d r s t j
  let F := Free (k := k) (l := l) (d i) r s t j
  have one : Can 1 := executes_step sh f hj (fun _ => Allowed.id) (implements_id _)
  have mul : ∀ {p q}, Can p → Can q → Can (p*q) := fun {_ _} => Executes.mul f hj
  have step (u : Addr m b) (p p' : Tag k l q) (ha : (u,p) ∈ F) (hb : (u,p') ∈ F)
      (h : TagEdge p p') : Can (swap (u,p) (u,p')) := by
    apply executes_step sh f hj _ (implements_tagSwap u h)
    exact f.supported hj (i := i) fun z hz => swap_apply_of_ne_of_ne
      (fun e => hz (e.symm ▸ ha)) (fun e => hz (e.symm ▸ hb))
  have both {a b : Addr m b} {u v : Tag k l q} (hab : addrDist a b = 1)
      (e : TagEdge u v) (hu : weight u.1 = s.c) (hv : weight v.1 = s.c)
      (au : (a,u) ∈ F) (bu : (b,u) ∈ F) (av : (a,v) ∈ F) (bv : (b,v) ∈ F) :
      Can (swap (a,u) (b,u) * swap (a,v) (b,v)) := by
    refine executes_step sh f hj (f.supported hj (i := i) ?_) (implements_doubleSwap hab e hu hv)
    intro z hz
    have avoid (x) (h : x ∈ F) : z ≠ x := fun e => hz (e.symm ▸ h)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (avoid _ av) (avoid _ bv),
      swap_apply_of_ne_of_ne (avoid _ au) (avoid _ bu)]
  obtain ⟨x,hx⟩ := weight_word_exists s.c (by omega : s.c ≤ k)
  obtain ⟨y,y',hy,hy',ey⟩ := annulus_edge (2*j+1) (by omega : 4*(2*j+1)+1 ≤ l)
  obtain ⟨z,z',_,_,ez⟩ := annulus_edge 0 (by omega : 4*0+1 ≤ q)
  rw [mem_annulus] at hy hy'
  let u := (x,y,z)
  let v := (x,y',z)
  let w := (x,y,z')
  have center {a : Addr m b} (ha : a ∈ (d i).G j) {y : Word l}
      (hy : 8*j+4 ≤ weight y ∧ weight y ≤ 8*j+5) (z : Word q) : (a,x,y,z) ∈ F :=
    Safe.free sh (f.valid i) hj (safe_center sh hj ha z (x := x) (y := y) ⟨hx.ge,by omega⟩ hy)
  have yy : 8*j+4 ≤ weight y ∧ weight y ≤ 8*j+5 := by omega
  have yy' : 8*j+4 ≤ weight y' ∧ weight y' ≤ 8*j+5 := by omega
  let R := Link (d i) r s t j Can
  have walk {a b} (ha : a ∈ (d i).G j) (hb : b ∈ (d i).G j) :
      ReflTransGen R (a,u) (b,u) := by
    refine ReflTransGen.lift (fun c => (c,u)) ?_ ((f.valid i).conn j hj a ha b hb)
    rintro c e ⟨h₁,h₂,edge⟩
    have cu := center h₁ yy z
    have eu := center h₂ yy z
    have cv := center h₁ yy' z
    have ev := center h₂ yy' z
    have ne : u ≠ v := by
      obtain ⟨a,h,_⟩ := ey
      exact fun H => h (congrFun (congrArg (fun t : Tag k l q => t.2.1) H) a)
    have nz : z' ≠ z := by
      obtain ⟨a,h,_⟩ := ez
      exact fun H => h (congrFun H.symm a)
    have ne' : w ≠ u := fun H => nz (congrArg (fun t : Tag k l q => t.2.2) H)
    have ne'' : w ≠ v := fun H => nz (congrArg (fun t : Tag k l q => t.2.2) H)
    have uv : TagEdge u v := .inr ⟨rfl,.inl ⟨ey,rfl⟩⟩
    have vu : TagEdge v u := .inr ⟨rfl,.inl ⟨cubeEdge_symm ey,rfl⟩⟩
    have uw : TagEdge u w := .inr ⟨rfl,.inr ⟨rfl,ez⟩⟩
    refine ⟨cu,eu,?_⟩
    have ce : c ≠ e := by
      intro he
      subst e
      simp [addrDist] at edge
    exact isolate mul (fun h => ce (congrArg Prod.fst h))
      (fun h => ne (congrArg Prod.snd h)) (fun h => ne (congrArg Prod.snd h))
      (fun h => ne' (congrArg Prod.snd h)) (fun h => ne' (congrArg Prod.snd h))
      (fun h => ne'' (congrArg Prod.snd h)) (fun h => ne'' (congrArg Prod.snd h))
      (both edge uv hx hx cu eu cv ev) (both edge vu hx hx cv ev cu eu)
      (step c u w cu (center h₁ yy z') uw)
  let S := Ends (k := k) (l := l) (d i) r s t j
  have path (a) (ha : a ∈ S) := path_to_center sh (f.valid i) hj hl hc step ha z hx yy
  have symm : Symmetric R := fun a b h => ⟨h.2.1,h.1,by simpa only [swap_comm b a] using h.2.2⟩
  obtain ⟨p,hp,hm⟩ := exists_perm_mapsTo S (fun _ : Unit => Lost (d i) r s t j)
    (fun _ => Dst (d i) r s t j) (fun _ => Set.subset_union_left) (fun _ => Set.subset_union_right)
    (fun a b h => (h (Subsingleton.elim a b)).elim) (fun a b h => (h (Subsingleton.elim a b)).elim)
    (fun _ => hvol)
  have can : Can p := can_of_fixes_compl S (fun _ _ => True) Can
    (fun _ ha _ hb => .single ⟨ha,hb,trivial⟩) one mul (fun a ha b hb _ => by
      obtain ⟨fa,pa⟩ := path a ha
      obtain ⟨fb,pb⟩ := path b hb
      have h : ReflTransGen R a b := pa.trans ((walk fa.1 fb.1).trans (ReflTransGen.symmetric symm pb))
      exact can_swap_of_path one mul (fun e => e.2.2) h) p hp
  refine ⟨p,can,fun z hz => hp z (fun h => hz (path z h).1),?_⟩
  intro a ha
  by_cases h : a ∈ region (d i) r t j
  · rw [hp a (by rintro (he|he); exact he.2 h; exact (dst_mem sh hj he).2 ha)]
    exact h
  · exact (dst_mem sh hj (hm () ⟨ha,h⟩)).1

end Sweep

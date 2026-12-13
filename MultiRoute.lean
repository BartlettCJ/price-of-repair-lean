import MultiRouteCube

/-! Permutation synthesis in one level of the multiple-fault construction. -/

namespace RepairMulti

open RepairPacking RepairCircuits Repair Equiv Relation Set

variable {m l b r : ℕ}

/-- A regular edge exchange together with whole-fibre flag toggles realizes an
individual flag edge at one end of the regular edge. -/
theorem can_swap_flag {Can : Perm (Point m l b) → Prop}
    (hmul : ∀ {p q}, Can p → Can q → Can (p * q)) {a c : Address m l} (hac : a ≠ c)
    (f : Word b) (i : Fin b) (hE : Can (swap (a, f) (c, f))) (hT : Can (flagToggle a i)) :
    Can (swap (a, f) (a, Repair.toggle i true f)) := by
  let E := swap (a, f) (c, f)
  let T := flagToggle a i
  let g := Repair.toggle i true f
  have hne : g ≠ f := by
    intro he
    have hi := congrFun he i
    simp only [g, Repair.toggle_at] at hi
    cases h : f i <;> simp [h] at hi
  have hTa : T (a, f) = (a, g) := by simp [T, flagToggle_apply, g]
  have hTc : T (c, f) = (c, f) := by simp [T, flagToggle_apply, hac.symm]
  have hcross : Can (swap (a, g) (c, f)) := by
    rw [← hTa, ← hTc, swap_apply_apply]
    exact hmul (hmul hT hE) hT
  have hEa : E (a, g) = (a, g) := swap_apply_of_ne_of_ne
    (fun h => hne (congrArg Prod.snd h)) (fun h => hac (congrArg Prod.fst h))
  have hEc : E (c, f) = (a, f) := swap_apply_right _ _
  rw [swap_comm, ← hEa, ← hEc, swap_apply_apply]
  exact hmul (hmul hE hcross) hE

private theorem pack_within {α : Type*} [Finite α] (D U V : Set α)
    (hU : U \ V ⊆ D) (hV : V \ U ⊆ D) (hcard : U.ncard ≤ V.ncard) :
    ∃ p : Perm α, (∀ x, x ∉ D → p x = x) ∧ MapsTo p U V := by
  classical
  let Keep := D ∩ (U ∩ V)
  let Src (i : Bool) := if i then Keep else U \ V
  let Dst (i : Bool) := if i then Keep else V \ U
  have hdSrc : Disjoint (U \ V) Keep := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.2.2)
  have hdDst : Disjoint (V \ U) Keep := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.2.1)
  have hSrc : ∀ i, Src i ⊆ D := by
    intro i
    cases i
    · exact hU
    · exact inter_subset_left
  have hDst : ∀ i, Dst i ⊆ D := by
    intro i
    cases i
    · exact hV
    · exact inter_subset_left
  have hsrc : ∀ i j, i ≠ j → Disjoint (Src i) (Src j) := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hdSrc
    · exact hdSrc.symm
    · exact (h rfl).elim
  have hdst : ∀ i j, i ≠ j → Disjoint (Dst i) (Dst j) := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hdDst
    · exact hdDst.symm
    · exact (h rfl).elim
  have hvol (i : Bool) : (Src i).ncard ≤ (Dst i).ncard := by
    cases i
    · exact (Set.ncard_le_ncard_iff_ncard_diff_le_ncard_diff (Set.toFinite U) (Set.toFinite V)).mp hcard
    · exact le_rfl
  obtain ⟨p, hp, hmap⟩ := exists_perm_mapsTo D Src Dst hSrc hDst hsrc hdst hvol
  refine ⟨p, hp, ?_⟩
  intro x hx
  by_cases hv : x ∈ V
  · by_cases hd : x ∈ D
    · exact (hmap true (show x ∈ Src true from ⟨hd, hx, hv⟩)).2.2
    · rwa [hp x hd]
  · exact (hmap false (show x ∈ Src false from ⟨hx, hv⟩)).1

namespace Layers

/-- Route the current initial level into its final level using only regular
edge exchanges and flag toggles whose ideal support is free. -/
theorem route (A : Layers m l b r) (hA : A.Valid) (j : ℕ) (hj : j ≤ r)
    (hvol : (A.I j).ncard ≤ (A.F j).ncard) (Can : Perm (Point m l b) → Prop)
    (hone : Can 1) (hmul : ∀ {p q}, Can p → Can q → Can (p * q))
    (hregular : ∀ p ∈ A.Free j, ∀ q ∈ A.Free j, p.2 = q.2 →
      ProductEdge CubeEdge CubeEdge p.1 q.1 → Can (swap p q))
    (hflag : ∀ a : Address m l, (∀ f : Word b, (a, f) ∈ A.Free j) →
      ∀ i : Fin b, Can (flagToggle a i)) :
    ∃ p : Perm (Point m l b), Can p ∧ (∀ z, z ∉ A.Free j → p z = z) ∧
      MapsTo p (A.I j) (A.F j) := by
  classical
  by_cases hout : (A.I j \ A.F j).Nonempty
  swap
  · refine ⟨1, hone, fun _ _ => rfl, ?_⟩
    intro z hz
    by_contra hn
    exact hout ⟨z, hz, hn⟩
  obtain ⟨z, hz⟩ := hout
  let rootData := z.1.1
  have rootL : rootData ∈ A.L j := (A.outgoing_shape hz).1
  have rootExt : rootData ∉ A.K j := (A.outgoing_shape hz).2.1
  have htagRoom : 4 * j + 1 ≤ l := by
    have := hA.tagRoom
    omega
  obtain ⟨tag, tag', htag, htag', htagEdge⟩ := annulus_edge j htagRoom
  obtain ⟨high, hhigh⟩ := weight_word_exists (j + 1) (by
    have := hA.flagRoom
    omega : j + 1 ≤ b)
  have hhigh' : j < weight high := by omega
  let root : Point m l b := ((rootData, tag), high)
  let Link : Point m l b → Point m l b → Prop :=
    fun p q => p ∈ A.Free j ∧ q ∈ A.Free j ∧ Can (swap p q)
  have linkSymm : Symmetric Link := fun p q h =>
    ⟨h.2.1, h.1, by simpa only [swap_comm q p] using h.2.2⟩
  have walkTag (x : Word m) (f : Word b) (D : Set (Word l))
      (hs : ∀ w ∈ D, ((x, w), f) ∈ A.Free j) {u v : Word l} (hpath : CubeWithin D u v) :
      ReflTransGen Link ((x, u), f) ((x, v), f) :=
    ReflTransGen.lift (fun w => ((x, w), f)) (fun a c h =>
      ⟨hs a h.1, hs c h.2.1, hregular _ (hs a h.1) _ (hs c h.2.1) rfl (Or.inr ⟨rfl, h.2.2⟩)⟩) hpath
  have walkData {x y : Word m} (hx : x ∈ A.L j) (hy : y ∈ A.L j)
      {f : Word b} (hf : j < weight f) : ReflTransGen Link ((x, tag), f) ((y, tag), f) :=
    ReflTransGen.lift (fun w => ((w, tag), f)) (fun u v h => by
      have ha := A.free_high_annulus hA (p := ((u, tag), f)) h.1 hf htag
      have hc := A.free_high_annulus hA (p := ((v, tag), f)) h.2.1 hf htag
      exact ⟨ha, hc, hregular _ ha _ hc rfl (Or.inl ⟨dist_eq_one.mp h.2.2, rfl⟩)⟩)
      (hA.connL j hj x hx y hy)
  have walkFlag (x : Word m) (hx : x ∈ A.L j) (he : x ∉ A.K j) (f g : Word b) :
      ReflTransGen Link ((x, tag), f) ((x, tag), g) := by
    have freeHere (f' : Word b) : ((x, tag), f') ∈ A.Free j :=
      A.free_exterior hA hj hx he (Or.inr htag.1)
    have freeThere (f' : Word b) : ((x, tag'), f') ∈ A.Free j :=
      A.free_exterior hA hj hx he (Or.inr htag'.1)
    have ha : (x, tag) ≠ (x, tag') := fun h => by
      obtain ⟨i, hi, _⟩ := htagEdge
      exact hi (congrFun (congrArg Prod.snd h) i)
    refine ReflTransGen.lift (fun w => ((x, tag), w)) ?_ (cube_connected f g)
    intro f' g' e
    refine ⟨freeHere f', freeHere g', ?_⟩
    obtain ⟨i, hi, heq⟩ := e
    have hflip : toggle i true f' = g' := (show Along i f' g' from ⟨hi, heq⟩).flip
    rw [← hflip]
    exact can_swap_flag hmul ha f' i
      (hregular _ (freeHere f') _ (freeThere f') rfl (Or.inr ⟨rfl, htagEdge⟩))
      (hflag (x, tag) freeHere i)
  let D : Set (Point m l b) := {p | p ∈ A.Free j ∧ ReflTransGen Link p root}
  have outInD : A.I j \ A.F j ⊆ D := by
    rintro ⟨⟨x, w⟩, f⟩ h
    obtain ⟨hx, he, hs⟩ := A.outgoing_shape h
    have hslot : weight f ≤ j ∨ w ∈ tagF l j := hs.imp_right (tagI_subset_tagF l j ·)
    refine ⟨A.free_exterior hA hj hx he hslot, ?_⟩
    let Tags : Set (Word l) := {u | weight f ≤ j ∨ u ∈ tagF l j}
    have hp : CubeWithin Tags w tag := by
      rcases hslot with hlow | hw
      · exact ReflTransGen.mono (fun _ _ e => ⟨Or.inl hlow, Or.inl hlow, e⟩) (cube_connected w tag)
      · exact ReflTransGen.mono (fun _ _ e => ⟨Or.inr e.1, Or.inr e.2.1, e.2.2⟩)
          (ball_connected _ ((mem_tagF _).mp hw) ((mem_tagF _).mp htag.1))
    have hwalk := walkTag x f Tags (fun _ hu => A.free_exterior hA hj hx he hu) hp
    exact hwalk.trans ((walkFlag x hx he f high).trans (walkData hx rootL hhigh'))
  have dstInD : A.F j \ A.I j ⊆ D := by
    rintro ⟨⟨x, w⟩, f⟩ h
    obtain ⟨hx, hf, hw⟩ := A.destination_shape hA hj h
    have hxL := hA.K_L j hj hx
    refine ⟨A.free_high_annulus hA hxL hf hw, ?_⟩
    have hwalk := walkTag x f (annulus l j) (fun _ hu => A.free_high_annulus hA hxL hf hu)
      (annulus_connected j hw htag)
    exact hwalk.trans ((walkData hxL rootL hf).trans (walkFlag rootData rootL rootExt f high))
  obtain ⟨p, hp, hmap⟩ := pack_within D (A.I j) (A.F j) outInD dstInD hvol
  have hroute : Can p := can_of_fixes_compl D (fun _ _ => True) Can
    (fun _ ha _ hb => .single ⟨ha, hb, trivial⟩) hone hmul (fun x hx y hy _ => by
      have hpath : ReflTransGen Link x y := hx.2.trans (ReflTransGen.symmetric linkSymm hy.2)
      exact can_swap_of_path hone hmul (fun h => h.2.2) hpath) p hp
  exact ⟨p, hroute, fun q hq => hp q (fun hd => hq hd.1), hmap⟩

end Layers
end RepairMulti

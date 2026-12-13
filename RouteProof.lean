import TagProgram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

namespace Repair
open RepairCircuits Equiv Relation
variable {ι A K X M W : Type}

def Fixes (D : Set X) (π : Perm (X × W)) : Prop :=
  ∀ z : X × W, z.1 ∉ D → π z = z

def Invariant (D : Set X) (U : Set (X × W)) : Prop :=
  ∀ z, z.1 ∈ D → ∀ y, y.1 ∈ D → z ∈ U → y ∈ U

theorem Fixes.maps {D : Set X} {π : Perm (X × W)} {U : Set (X × W)}
    (h : Fixes D π) (k : Invariant D U) : Set.MapsTo π U U := by
  intro x hx
  by_cases he : x.1 ∈ D
  · apply k x he (π x) _ hx
    by_contra ho
    exact ho ((π.injective (h (π x) ho)).symm ▸ he)
  · rwa [h x he]

theorem Fixes.mul {D : Set X} {π σ : Perm (X × W)}
    (h : Fixes D π) (g : Fixes D σ) : Fixes D (π * σ) :=
  fun z hz => by simp only [Perm.mul_apply,g z hz,h z hz]

theorem fixesSwap [DecidableEq X] [DecidableEq W] {x y : X} {D : Set X}
    (hx : x ∈ D) (hy : y ∈ D) (w v : W) : Fixes D (Equiv.swap (x,w) (y,v)) := by
  rintro ⟨z,t⟩ hz
  have ne : z ≠ x := by rintro rfl; exact hz hx
  have nf : z ≠ y := by rintro rfl; exact hz hy
  simp [Equiv.swap_apply_def,ne,nf]

namespace Layout
variable (L : Layout ι A K) (e : Bits A ≃ X)

def view (x : Bits ι) := (e (L.readA x), L.readW x)

variable [DecidableEq ι]
structure Safe (C U : M → Set (X × Tags K)) (π : Perm (X × Tags K)) (p : Gates ι) : Prop where
  ideal : ∀ x, L.view e (run p x) = π (L.view e x)
  quiet : L.quiet p
  disturbed : ∀ {s u i}, Trace p s [i] u → ∀ m, L.view e s ∈ C m → L.view e u ∈ U m

def Can (D : Set X) (C U : M → Set (X × Tags K)) (π : Perm (X × Tags K)) : Prop :=
  Fixes D π ∧ ∃ p, L.Safe e C U π p

variable {L e} {C U : M → Set (X × Tags K)} {π σ : Perm (X × Tags K)}
  {p q : Gates ι} {D : Set X}

theorem Safe.append (a : L.Safe e C U π p) (b : L.Safe e C U σ q)
    (hc : ∀ m, Set.MapsTo π (C m) (C m)) (hu : ∀ m, Set.MapsTo σ (U m) (U m)) :
    L.Safe e C U (σ * π) (p ++ q) := by
  refine ⟨fun x => by simp only [run_append,b.ideal,a.ideal,Perm.mul_apply],
    L.quiet_append a.quiet b.quiet,?_⟩
  intro s u i tr m h
  rcases tr.one i with ⟨z,hz,rfl⟩ | hit
  · rw [b.ideal]; exact hu m (a.disturbed hz m h)
  · exact b.disturbed hit m (by rw [a.ideal]; exact hc m h)

theorem Can.mul (hc : ∀ m, Invariant D (C m)) (hu : ∀ m, Invariant D (U m))
    (a : L.Can e D C U π) (b : L.Can e D C U σ) : L.Can e D C U (π * σ) := by
  obtain ⟨ha,p,g⟩ := a
  obtain ⟨hb,q,f⟩ := b
  exact ⟨ha.mul hb,_,f.append g (fun m => hb.maps (hc m)) (fun m => ha.maps (hu m))⟩

def Respects (R : X → X → Prop) (e : Bits A ≃ X) : Prop :=
  ∀ x y, CubeEdge x y ↔ R (e x) (e y)

theorem translate (R : X → X → Prop) (he : Respects R e) {x y : Point A K}
    (h : Envelope CubeEdge rare x y) :
    Envelope R rare (e x.1,x.2) (e y.1,y.2) := by
  have k (a b : Bits A) : Close CubeEdge a b → Close R (e a) (e b) :=
    fun z => z.imp (congrArg e) (he a b).mp
  rcases h with d | ⟨a,b,z,hz,hy⟩
  · exact Or.inl (k _ _ d)
  · exact Or.inr ⟨a,b,e z,k _ _ hz,k _ _ hy⟩

def Absorbs (R : X → X → Prop) (C U : M → Set (X × Tags K)) : Prop :=
  ∀ m x y, x ∈ C m → Envelope R rare x y → y ∈ U m

theorem fromOp {R : X → X → Prop} (he : Respects R e) (ab : Absorbs R C U)
    {ρ : Perm (Point A K)} (op : L.Op p ρ)
    (eq : ∀ z, (e (ρ z).1,(ρ z).2) = π (e z.1,z.2)) :
    L.Safe e C U π p := by
  refine ⟨?_,op.quiet,fun tr m h => ab m _ _ h (translate R he (op.hit tr))⟩
  intro x
  change (e (L.read (run p x)).1,(L.read (run p x)).2) = _
  rw [op.ideal]
  exact eq _

variable [DecidableEq A] [DecidableEq K]

omit [DecidableEq K] in
theorem noGates (L : Layout ι A K) : L.Op [] 1 := by
  refine ⟨fun _ => rfl,fun _ _ => ⟨(fun _ h => by cases h),(fun _ h => by cases h),fun _ => rfl⟩,?_⟩
  intro s u i h
  cases h with
  | hit _ k =>
    rw [k.clean_eq]
    left
    change Close CubeEdge (L.readA s) (L.readA (toggle i true s))
    by_cases hi : ∃ j, L.addr j = i
    · obtain ⟨j,rfl⟩ := hi
      apply closeOf (i := j)
      intro a ha; simp [readA,toggle,ha]
    · left; funext j
      exact (toggle_ne (show L.addr j ≠ i from fun h => hi ⟨j,h⟩) _ _).symm

omit [DecidableEq A] [DecidableEq K] in
theorem map_swap [DecidableEq (Bits A)] [DecidableEq (Tags K)] [DecidableEq X]
    (e : Bits A ≃ X) (x y z : Point A K) :
    let f := fun a : Point A K => (e a.1,a.2)
    f (Equiv.swap x y z) = Equiv.swap (f x) (f y) (f z) := by
  dsimp only
  simp only [Equiv.swap_apply_def,Prod.mk.injEq,e.injective.eq_iff,← Prod.ext_iff]
  split_ifs <;> rfl

theorem compilePerm [Finite ι] [Finite A] [Finite K] [Nonempty K] [Finite X]
    (L : Layout ι A K) (e : Bits A ≃ X) {R : X → X → Prop} (he : Respects R e)
    (conn : ∀ x ∈ D, ∀ y ∈ D, ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ R a b) x y)
    (hc : ∀ m, Invariant D (C m)) (hu : ∀ m, Invariant D (U m)) (ab : Absorbs R C U)
    (fix : Fixes D π) : ∃ p, L.Safe e C U π p := by
  classical
  letI := Fintype.ofFinite K
  let k := Classical.choice (inferInstance : Nonempty K)
  let w : Tags K := fun j => j.isSome
  have aw : vacant ≠ w := fun h => by have := congrFun h (some k); contradiction
  have bw : marked ≠ w := fun h => by have := congrFun h (some k); contradiction
  suffices L.Can e D C U π from this.2
  refine can_of_fixes_fibre_compl D R CubeEdge vacant marked w exceptionEdge.ne aw bw
    (L.Can e D C U) conn cube_connected
    ⟨fun _ _ => rfl, [],fromOp he ab L.noGates (fun _ => rfl)⟩
    (Can.mul hc hu) ?_ ?_ π fix
  · rintro x hx s t ⟨j,hj,hu'⟩
    obtain ⟨p,op⟩ := L.tag_op (e.symm x) (j := j) (w := s) (v := t) ⟨hj,hu'⟩
    refine ⟨fixesSwap hx hx _ _,p,fromOp he ab op ?_⟩
    intro z
    simpa only [e.apply_symm_apply] using map_swap e (e.symm x,s) (e.symm x,t) z
  · intro x hx y hy _ r
    obtain ⟨i,f,g⟩ := (he (e.symm x) (e.symm y)).mpr (by simpa using r)
    obtain ⟨p,op⟩ := L.address_op (i := i) (a := e.symm x) (b := e.symm y) ⟨f,g⟩
    refine ⟨(fixesSwap hx hy _ _).mul (fixesSwap hx hy _ _),p,fromOp he ab op ?_⟩
    intro z
    let m := Equiv.swap (e.symm x,(marked : Tags K)) (e.symm y,marked)
    have one := map_swap e (e.symm x,vacant) (e.symm y,vacant) (m z)
    have two := map_swap e (e.symm x,marked) (e.symm y,marked) z
    simp only [e.apply_symm_apply,m] at one two
    simp only [Perm.mul_apply,one,two]

end Layout
end Repair

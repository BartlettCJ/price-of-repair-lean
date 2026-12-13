import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-! Finite private Hamming regions for a family of messages. -/

namespace RepairPacking

open Finset
open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → Bool

abbrev zero {m : ℕ} : Word m := fun _ => false

def dist {m : ℕ} (x y : Word m) : ℕ :=
  (univ.filter fun k => x k ≠ y k).card

@[simp] theorem dist_self {m : ℕ} (x : Word m) : dist x x = 0 := by
  simp [dist]

@[simp] theorem dist_eq_zero {m : ℕ} {x y : Word m} : dist x y = 0 ↔ x = y := by
  simp [dist, filter_eq_empty_iff, funext_iff]

theorem dist_comm {m : ℕ} (x y : Word m) : dist x y = dist y x := by
  simp_rw [dist, ne_comm]

theorem dist_eq_one {m : ℕ} {x y : Word m} : dist x y = 1 ↔
    ∃ i : Fin m, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [dist, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h (j : Fin m) : x j ≠ y j ↔ j = i := by
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
        (show j ∈ (univ.filter fun k => x k ≠ y k) ↔ j ∈ ({i} : Finset (Fin m)) by rw [hi])
    exact ⟨i, (h i).mpr rfl, fun j hj => not_ne_iff.mp (fun hne => hj ((h j).mp hne))⟩
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => by_contra fun hne => hj (heq j hne), fun hj => hj ▸ hi⟩

theorem dist_triangle {m : ℕ} (x y z : Word m) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  refine (card_le_card ?_).trans (card_union_le _ _)
  rw [← filter_or]
  exact monotone_filter_right _ fun k h => (h.ne_or_ne _).imp_right Ne.symm

def ball {m : ℕ} (centre : Word m) (radius : ℕ) : Finset (Word m) :=
  univ.filter fun x => dist x centre ≤ radius

@[simp] theorem mem_ball {m radius : ℕ} {centre x : Word m} :
    x ∈ ball centre radius ↔ dist x centre ≤ radius := by
  simp [ball]

def volume (m radius : ℕ) : ℕ := (ball (zero : Word m) radius).card

private def shift {m : ℕ} (a x : Word m) : Word m := fun k => a k ^^ x k

private theorem shift_shift {m : ℕ} (a x : Word m) : shift a (shift a x) = x := by
  funext k
  simp [shift, ← Bool.xor_assoc]

private theorem dist_shift {m : ℕ} (a x y : Word m) :
    dist (shift a x) (shift a y) = dist x y := by
  simp only [dist, shift, ne_eq, Bool.xor_right_inj]

private theorem shift_swap {m : ℕ} (a b : Word m) : shift (shift a b) a = b := by
  funext k
  unfold shift
  rw [Bool.xor_comm (a k) (b k), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem card_ball {m : ℕ} (a : Word m) (radius : ℕ) : (ball a radius).card = volume m radius := by
  have ha : shift a a = zero := by funext k; exact Bool.xor_self (a k)
  refine card_bij' (fun x _ => shift a x) (fun x _ => shift a x) ?_ ?_
    (fun x _ => shift_shift a x) (fun x _ => shift_shift a x)
  · intro x hx
    simp only [mem_ball] at hx ⊢
    simpa only [← ha, dist_shift] using hx
  · intro x hx
    simp only [mem_ball] at hx ⊢
    simpa only [← ha, ← dist_shift a (shift a x) a, shift_shift] using hx

def trimmed {m M : ℕ} (centres : Fin M → Word m) (i : Fin M) (radius margin : ℕ) :
    Finset (Word m) := by
  classical
  exact (ball (centres i) radius).filter
    fun x => ∀ j : Fin M, j ≠ i → dist x (centres i) + margin < dist x (centres j)

@[simp] theorem mem_trimmed {m M radius margin : ℕ} {centres : Fin M → Word m}
    {i : Fin M} {x : Word m} : x ∈ trimmed centres i radius margin ↔
    dist x (centres i) ≤ radius ∧
      ∀ j : Fin M, j ≠ i → dist x (centres i) + margin < dist x (centres j) := by
  classical
  simp [trimmed]

theorem trimmed_subset_ball {m M : ℕ} (centres : Fin M → Word m)
    (i : Fin M) (radius margin : ℕ) : trimmed centres i radius margin ⊆ ball (centres i) radius :=
  fun _ hx => mem_ball.mpr (mem_trimmed.mp hx).1

/-- The two-sided movement of the Hamming distances consumes at most twice the move length. -/
theorem mem_trimmed_of_dist_le {m M radius margin radius' margin' t : ℕ}
    {centres : Fin M → Word m} {i : Fin M} {x y : Word m}
    (hx : x ∈ trimmed centres i radius margin) (hxy : dist y x ≤ t)
    (hr : radius + t ≤ radius') (hg : margin' + 2 * t ≤ margin) :
    y ∈ trimmed centres i radius' margin' := by
  obtain ⟨hx, hmargin⟩ := mem_trimmed.mp hx
  have hcentre := dist_triangle y x (centres i)
  refine mem_trimmed.mpr ⟨by omega, fun j hj => ?_⟩
  have hother := dist_triangle x y (centres j)
  have hxy' : dist x y ≤ t := dist_comm y x ▸ hxy
  have := hmargin j hj
  omega

/-- The margin gives disjoint closed neighbourhoods, even at the endpoints of the bound. -/
theorem trimmed_dist_gt {m M radius radius' margin margin' t : ℕ}
    {centres : Fin M → Word m} {i j : Fin M} {x y : Word m} (hij : i ≠ j)
    (hx : x ∈ trimmed centres i radius margin) (hy : y ∈ trimmed centres j radius' margin')
    (h : 2 * t ≤ margin + margin') : t < dist x y := by
  have hx' := (mem_trimmed.mp hx).2 j hij.symm
  have hy' := (mem_trimmed.mp hy).2 i hij
  have h1 := dist_triangle x y (centres j)
  have h2 := dist_triangle y x (centres i)
  rw [dist_comm y x] at h2
  omega

def neighbourhood {m : ℕ} (S : Finset (Word m)) (t : ℕ) : Finset (Word m) := by
  classical
  exact univ.filter fun y => ∃ x ∈ S, dist y x ≤ t

@[simp] theorem mem_neighbourhood {m t : ℕ} {S : Finset (Word m)} {y : Word m} :
    y ∈ neighbourhood S t ↔ ∃ x ∈ S, dist y x ≤ t := by
  classical
  simp [neighbourhood]

theorem subset_neighbourhood {m t : ℕ} {S : Finset (Word m)} : S ⊆ neighbourhood S t :=
  fun x hx => mem_neighbourhood.mpr ⟨x, hx, by simp⟩

theorem neighbourhood_subset_ball {m radius t : ℕ} {S : Finset (Word m)} {c : Word m}
    (hS : S ⊆ ball c radius) : neighbourhood S t ⊆ ball c (radius + t) := by
  intro y hy
  obtain ⟨x, hx, hdist⟩ := mem_neighbourhood.mp hy
  have hx' := mem_ball.mp (hS hx)
  have := dist_triangle y x c
  exact mem_ball.mpr (by omega)

theorem neighbourhood_neighbourhood_subset {m t u : ℕ} {S : Finset (Word m)} :
    neighbourhood (neighbourhood S t) u ⊆ neighbourhood S (t + u) := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_neighbourhood.mp hz
  obtain ⟨x, hx, hyx⟩ := mem_neighbourhood.mp hy
  have := dist_triangle z y x
  exact mem_neighbourhood.mpr ⟨x, hx, by omega⟩

theorem disjoint_neighbourhood_trimmed {m M radius margin t : ℕ}
    {centres : Fin M → Word m} {i j : Fin M} (hij : i ≠ j) (h : 2 * t ≤ margin) :
    Disjoint (neighbourhood (trimmed centres i radius margin) t)
      (neighbourhood (trimmed centres j radius margin) t) := by
  refine disjoint_left.mpr fun z hi hj => ?_
  obtain ⟨x, hx, hzx⟩ := mem_neighbourhood.mp hi
  obtain ⟨y, hy, hzy⟩ := mem_neighbourhood.mp hj
  have hsep := trimmed_dist_gt (t := 2 * t) hij hx hy (by omega)
  have hpath := dist_triangle x z y
  rw [dist_comm x z] at hpath
  omega

/-! A path can approach a fixed word by correcting one mismatch at each edge. -/

def PathWithin {m : ℕ} (S : Finset (Word m)) (x y : Word m) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b = 1) x y

theorem PathWithin.symm {m : ℕ} {S : Finset (Word m)} {x y : Word m}
    (h : PathWithin S x y) : PathWithin S y x := by
  refine Relation.ReflTransGen.symmetric (r := fun a b => a ∈ S ∧ b ∈ S ∧ dist a b = 1) ?_ h
  intro a b hab
  exact ⟨hab.2.1, hab.1, dist_comm a b ▸ hab.2.2⟩

theorem PathWithin.mono {m : ℕ} {S T : Finset (Word m)} {x y : Word m}
    (h : PathWithin S x y) (hst : S ⊆ T) : PathWithin T x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨hst hab.1, hst hab.2.1, hab.2.2⟩) h

private theorem exists_step_toward {m : ℕ} {x c : Word m} (hne : x ≠ c) :
    ∃ y : Word m, dist x y = 1 ∧ dist y c + 1 = dist x c := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ c k := by simpa [funext_iff] using hne
  let y := Function.update x k (c k)
  have hstep : (univ.filter fun i => x i ≠ y i) = {k} := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [y, hk]
    · simp [y, hi, Function.update_of_ne hi]
  have happroach : (univ.filter fun i => y i ≠ c i) =
      (univ.filter fun i => x i ≠ c i).erase k := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [y]
    · simp [y, hi, Function.update_of_ne hi]
  refine ⟨y, ?_, ?_⟩
  · simp [dist, hstep]
  · change (univ.filter fun i => y i ≠ c i).card + 1 = _
    rw [happroach]
    exact card_erase_add_one (by simp [hk])

private theorem path_toward {m : ℕ} {S : Finset (Word m)} {c : Word m}
    (hstep : ∀ x ∈ S, ∀ y, dist x y = 1 → dist y c + 1 = dist x c → y ∈ S)
    {x : Word m} (hx : x ∈ S) : PathWithin S x c := by
  generalize hd : dist x c = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases heq : x = c
    · subst x
      exact Relation.ReflTransGen.refl
    · obtain ⟨y, hxy, hyc⟩ := exists_step_toward heq
      have hy := hstep x hx y hxy hyc
      exact Relation.ReflTransGen.head ⟨hx, hy, hxy⟩ (ih _ (by omega) hy rfl)

/-- Correcting a mismatch with the centre preserves all trimmed margins. -/
theorem trimmed_path {m M radius margin : ℕ} {centres : Fin M → Word m}
    {i : Fin M} {x y : Word m} (hx : x ∈ trimmed centres i radius margin)
    (hy : y ∈ trimmed centres i radius margin) : PathWithin (trimmed centres i radius margin) x y := by
  have hstep : ∀ a ∈ trimmed centres i radius margin, ∀ b, dist a b = 1 →
      dist b (centres i) + 1 = dist a (centres i) → b ∈ trimmed centres i radius margin := by
    intro a ha b hab hbc
    obtain ⟨har, hag⟩ := mem_trimmed.mp ha
    refine mem_trimmed.mpr ⟨by omega, fun j hj => ?_⟩
    have := hag j hj
    have := dist_triangle a b (centres j)
    omega
  exact Relation.ReflTransGen.trans (path_toward hstep hx) (path_toward hstep hy).symm

theorem neighbourhood_trimmed_path {m M radius margin t : ℕ} {centres : Fin M → Word m}
    {i : Fin M} {x y : Word m} (hx : x ∈ neighbourhood (trimmed centres i radius margin) t)
    (hy : y ∈ neighbourhood (trimmed centres i radius margin) t) :
    PathWithin (neighbourhood (trimmed centres i radius margin) t) x y := by
  have reach : ∀ z ∈ neighbourhood (trimmed centres i radius margin) t,
      ∃ c ∈ trimmed centres i radius margin,
        PathWithin (neighbourhood (trimmed centres i radius margin) t) z c := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_neighbourhood.mp hz
    have hpath : PathWithin (ball c t) z c := by
      apply path_toward _ (mem_ball.mpr hzc)
      intro a ha b _ hba
      have := mem_ball.mp ha
      exact mem_ball.mpr (by omega)
    exact ⟨c, hc, hpath.mono fun w hw => mem_neighbourhood.mpr ⟨c, hc, mem_ball.mp hw⟩⟩
  obtain ⟨a, ha, hxa⟩ := reach x hx
  obtain ⟨b, hb, hyb⟩ := reach y hy
  exact hxa.trans (((trimmed_path ha hb).mono subset_neighbourhood).trans hyb.symm)

/-- An upper bound for the one-rival loss, with candidate and rival radii fixed. -/
private def pairLoss {m : ℕ} (radius cap : ℕ) (a b : Word m) : ℕ :=
  ((ball b cap).filter fun x => x ∈ ball a radius).card

private theorem pairLoss_comm {m : ℕ} (radius cap : ℕ) (a b : Word m) :
    pairLoss radius cap a b = pairLoss radius cap b a := by
  let d := shift a b
  have ha : shift d a = b := shift_swap a b
  have hb : shift d b = a := by rw [← ha, shift_shift]
  unfold pairLoss
  have maps (x : Word m) :
      (x ∈ ball b cap ∧ x ∈ ball a radius) ↔
      (shift d x ∈ ball a cap ∧ shift d x ∈ ball b radius) := by
    simp only [mem_ball]
    nth_rw 2 [← hb]
    nth_rw 3 [← ha]
    rw [dist_shift, dist_shift]
  refine card_bij' (fun x _ => shift d x) (fun x _ => shift d x) ?_ ?_
    (fun x _ => shift_shift d x) (fun x _ => shift_shift d x)
  · simpa only [mem_filter] using fun x => (maps x).mp
  · intro x hx
    apply mem_filter.mpr ((maps (shift d x)).mpr ?_)
    simpa only [shift_shift] using mem_filter.mp hx

private theorem sum_pairLoss {m : ℕ} (radius cap : ℕ) (b : Word m) :
    ∑ a : Word m, pairLoss radius cap a b = volume m cap * volume m radius := by
  classical
  unfold pairLoss
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  rw [sum_const_nat (m := volume m radius)]
  · rw [card_ball]
  · intro x _
    rw [← sum_filter, ← card_eq_sum_ones]
    have he : (univ.filter fun a : Word m => x ∈ ball a radius) = ball x radius := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_ball, dist_comm x a]
    rw [he, card_ball]

section MinimumEnergy

variable {α : Type*} {M : ℕ}

private def others (i : Fin M) : Finset (Fin M) := univ.erase i

private def row (cost : α → α → ℕ) (f : Fin M → α) (i : Fin M) : ℕ :=
  ∑ j ∈ others i, cost (f i) (f j)

private def energy (cost : α → α → ℕ) (f : Fin M → α) : ℕ :=
  ∑ i : Fin M, row cost f i

private theorem energy_split (cost : α → α → ℕ) (hsym : ∀ a b, cost a b = cost b a)
    (f : Fin M → α) (i : Fin M) :
    energy cost f = (∑ j ∈ others i, ∑ k ∈ (others i).erase j, cost (f j) (f k)) +
      row cost f i + row cost f i := by
  unfold energy
  rw [← sum_erase_add univ (row cost f) (mem_univ i)]
  change (∑ j ∈ others i, row cost f j) + row cost f i = _
  have split (j : Fin M) (hj : j ∈ others i) :
      row cost f j = (∑ k ∈ (others i).erase j, cost (f j) (f k)) + cost (f i) (f j) := by
    have hij : i ∈ others j := by
      simp only [others, mem_erase, mem_univ, and_true] at hj ⊢
      exact hj.symm
    unfold row
    rw [← sum_erase_add (others j) _ hij, hsym (f j) (f i)]
    congr 2
    ext k
    simp [others, and_comm]
  rw [sum_congr rfl split, sum_add_distrib]
  rfl

private theorem exists_bounded_rows [Fintype α] [Nonempty α]
    (cost : α → α → ℕ) (hsym : ∀ a b, cost a b = cost b a)
    (bound : ℕ) (hbound : ∀ b, ∑ a : α, cost a b ≤ bound) :
    ∃ f : Fin M → α, ∀ i, row cost f i * Fintype.card α ≤ (M - 1) * bound := by
  classical
  let f₀ : Fin M → α := fun _ => Classical.choice (inferInstance : Nonempty α)
  obtain ⟨f, _, hf⟩ := exists_min_image (univ : Finset (Fin M → α)) (energy cost)
    ⟨f₀, mem_univ _⟩
  refine ⟨f, fun i => ?_⟩
  have hmin (a : α) : row cost f i ≤ ∑ j ∈ others i, cost a (f j) := by
    let g := Function.update f i a
    have hg : energy cost f ≤ energy cost g := hf g (mem_univ _)
    have hsame (j : Fin M) (hj : j ∈ others i) : g j = f j := by
      exact Function.update_of_ne (ne_of_mem_erase hj) _ _
    have hrows : row cost g i = ∑ j ∈ others i, cost a (f j) := by
      unfold row
      refine sum_congr rfl fun j hj => ?_
      rw [hsame j hj]
      simp [g]
    have hrest :
        (∑ j ∈ others i, ∑ k ∈ (others i).erase j, cost (g j) (g k)) =
        ∑ j ∈ others i, ∑ k ∈ (others i).erase j, cost (f j) (f k) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      rw [hsame j hj, hsame k (mem_of_mem_erase hk)]
    rw [energy_split cost hsym f i, energy_split cost hsym g i, hrest, hrows] at hg
    omega
  calc
    row cost f i * Fintype.card α = ∑ _ : α, row cost f i := by
      rw [sum_const_nat fun _ _ => rfl, card_univ, Nat.mul_comm]
    _ ≤ ∑ a : α, ∑ j ∈ others i, cost a (f j) := sum_le_sum fun a _ => hmin a
    _ = ∑ j ∈ others i, ∑ a : α, cost a (f j) := sum_comm
    _ ≤ ∑ _j ∈ others i, bound := sum_le_sum fun j _ => hbound (f j)
    _ = (M - 1) * bound := by
      rw [sum_const_nat fun _ _ => rfl, others, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]

end MinimumEnergy

private theorem lost_le_row {m M radius margin maxRadius maxMargin : ℕ}
    (centres : Fin M → Word m) (i : Fin M) (hr : radius ≤ maxRadius) (hg : margin ≤ maxMargin) :
    ((ball (centres i) radius) \ (trimmed centres i radius margin)).card ≤
      row (pairLoss maxRadius (maxRadius + maxMargin)) centres i := by
  classical
  let losses (j : Fin M) :=
    (ball (centres j) (maxRadius + maxMargin)).filter fun x => x ∈ ball (centres i) maxRadius
  apply le_trans _ (card_biUnion_le (s := others i) (t := losses))
  refine card_le_card fun x hx => ?_
  obtain ⟨hx, hb⟩ := mem_sdiff.mp hx
  have hx' := mem_ball.mp hx
  have hex : ¬ ∀ j : Fin M, j ≠ i → dist x (centres i) + margin < dist x (centres j) :=
    fun hm => hb (mem_trimmed.mpr ⟨hx', hm⟩)
  obtain ⟨j, hj⟩ := not_forall.mp hex
  have hne : j ≠ i := fun h => hj fun h' => (h' h).elim
  have hbad : dist x (centres j) ≤ dist x (centres i) + margin :=
    Nat.le_of_not_gt (fun h => hj fun _ => h)
  refine mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩
  exact mem_filter.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr (by omega)⟩

/-- One family of `M` centres bounds the number of candidates lost by every message and every
smaller radius and margin. A positive lower bound on the surviving count forces distinct centres.
The averaging argument counts one rival in a ball of radius `maxRadius + maxMargin`. -/
theorem exists_trimmed_card_bound (m M maxRadius maxMargin : ℕ) :
    ∃ centres : Fin M → Word m, ∀ (i : Fin M) (radius margin : ℕ),
      radius ≤ maxRadius → margin ≤ maxMargin →
      (volume m radius - (trimmed centres i radius margin).card) * 2 ^ m ≤
        (M - 1) * (volume m (maxRadius + maxMargin) * volume m maxRadius) := by
  classical
  obtain ⟨centres, hcentres⟩ := exists_bounded_rows (M := M)
    (pairLoss (m := m) maxRadius (maxRadius + maxMargin))
    (pairLoss_comm maxRadius (maxRadius + maxMargin))
    (volume m (maxRadius + maxMargin) * volume m maxRadius)
    (fun b => (sum_pairLoss maxRadius (maxRadius + maxMargin) b).le)
  refine ⟨centres, fun i radius margin hr hg => ?_⟩
  have hbound := hcentres i
  rw [show Fintype.card (Word m) = 2 ^ m by
    rw [Fintype.card_pi_const, Fintype.card_bool]] at hbound
  have h := lost_le_row centres i hr hg
  rw [card_sdiff (trimmed_subset_ball centres i radius margin), card_ball] at h
  exact (Nat.mul_le_mul_right _ h).trans hbound

end RepairPacking

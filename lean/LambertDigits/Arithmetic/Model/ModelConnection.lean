import LambertDigits.Arithmetic.Model.ArrayParameter
import LambertDigits.Arithmetic.Model.EntropyElementary
import LambertDigits.Arithmetic.Model.PoissonAtom

/-!
# From the coupled arithmetic model to S-B and S-P

The independent Poisson field is retained at every candidate. Only
the remainder variable is set to zero at unread shifts. Only then
is the distribution projected to the target lists actually used.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

/-- Pushforwards are computed functorially, without a finite target type. -/
theorem image_composition_mass {A B C : Type} (p : DiscreteDistribution A)
    (f : A → B) (g : B → C) (c : C) :
    ((p.image f).image g).mass c = (p.image (fun a => g (f a))).mass c := by
  have h := (fiber_summable p (fun a => g (f a)) c).hasSum.tsum_fiberwise f
  have heq : (fun b : B => ∑' a : f ⁻¹' {b},
      if g (f a.val) = c then p.mass a.val else 0) =
      (fun b => if g b = c then (p.image f).mass b else 0) := by
    funext b
    have hfiber : (∑' a : f ⁻¹' {b}, if g (f a.val) = c then p.mass a.val else 0) =
        ∑' a : A, (f ⁻¹' {b}).indicator
          (fun a => if g (f a) = c then p.mass a else 0) a := by
      convert (_root_.tsum_subtype (f ⁻¹' {b})
        (fun a => if g (f a) = c then p.mass a else 0)) using 1
    rw [hfiber]
    by_cases hb : g b = c
    · simp only [hb, if_true, image_mass]
      apply tsum_congr
      intro a
      by_cases ha : f a = b <;> simp [ha, hb]
    · simp only [hb, if_false]
      have hz : (fun a : A => (f ⁻¹' {b}).indicator
          (fun a => if g (f a) = c then p.mass a else 0) a) = fun _ => 0 := by
        funext a
        by_cases ha : f a = b <;> simp [ha, hb]
      rw [hz, tsum_zero]
  rw [heq] at h
  exact h.tsum_eq

theorem image_fst_mass {A B : Type} (p : DiscreteDistribution (A × B)) (a : A) :
    (p.image Prod.fst).mass a = ∑' b, p.mass (a, b) := by
  rw [image_mass, (fiber_summable p Prod.fst a).tsum_prod]
  rw [tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [ha']

theorem image_snd_mass {A B : Type} (p : DiscreteDistribution (A × B)) (b : B) :
    (p.image Prod.snd).mass b = ∑' a, p.mass (a, b) := by
  rw [image_mass, (fiber_summable p Prod.snd b).tsum_prod]
  apply tsum_congr
  intro a
  simp

theorem image_equiv_mass {A B : Type} (p : DiscreteDistribution A) (e : A ≃ B) (b : B) :
    (p.image e).mass b = p.mass (e.symm b) := by
  rw [image_mass]
  have hpred (a : A) : e a = b ↔ a = e.symm b := e.eq_symm_apply.symm
  simp only [hpred]
  simp

def product {A B : Type} (p : DiscreteDistribution A) (q : DiscreteDistribution B) :
    DiscreteDistribution (A × B) where
  mass := fun ab => p.mass ab.1 * q.mass ab.2
  nonneg := fun ab => mul_nonneg (p.nonneg _) (q.nonneg _)
  sum := by
    have hs := p.sum.summable.mul_of_nonneg q.sum.summable p.nonneg q.nonneg
    simpa only [one_mul] using p.sum.mul q.sum hs

@[simp] theorem product_mass {A B : Type} (p : DiscreteDistribution A)
    (q : DiscreteDistribution B) (ab : A × B) :
    (p.product q).mass ab = p.mass ab.1 * q.mass ab.2 := rfl

theorem image_constant {A B : Type} (p : DiscreteDistribution A) (b c : B) :
    (p.image (fun _ => b)).mass c = if c = b then 1 else 0 := by
  rw [image_mass]
  by_cases hc : c = b
  · subst c
    simp only [if_true]
    exact p.sum.tsum_eq
  · simp [Ne.symm hc, hc]

set_option maxHeartbeats 800000 in
/-- Adding an independent remainder of arbitrary distribution cannot
increase the largest atom of the first factor. -/
theorem additions_image_atom_le (p q : DiscreteDistribution ℕ) (a : ℝ)
    (hp : ∀ z, p.mass z ≤ a) (y : ℕ) :
    ((p.product q).image (fun zw : ℕ × ℕ => zw.1 + zw.2)).mass y ≤ a := by
  let f : ℕ × ℕ → ℝ := fun zw =>
    if zw.1 + zw.2 = y then p.mass zw.1 * q.mass zw.2 else 0
  have hs : Summable f :=
    (fiber_summable (p.product q) (fun zw => zw.1 + zw.2) y).congr (fun zw => by
      by_cases h : zw.1 + zw.2 = y <;> simp only [f, h, if_true, if_false, product_mass])
  have hf (w : ℕ) : (∑' z, f (z, w)) ≤ a * q.mass w := by
    by_cases hwy : w ≤ y
    · have hz : (∑' z, f (z, w)) = p.mass (y - w) * q.mass w := by
        rw [tsum_eq_single (y - w)]
        · simp [f, Nat.sub_add_cancel hwy]
        · intro z hzne
          have hn : z + w ≠ y := by omega
          simp [f, hn]
      rw [hz]
      exact mul_le_mul_of_nonneg_right (hp _) (q.nonneg _)
    · have hz : (∑' z, f (z, w)) = 0 := by
        have hzero : (fun z => f (z, w)) = fun _ => 0 := by
          funext z
          have hn : z + w ≠ y := by omega
          simp [f, hn]
        rw [hzero, tsum_zero]
      rw [hz]
      have ha : 0 ≤ a := (p.nonneg 0).trans (hp 0)
      exact mul_nonneg ha (q.nonneg _)
  calc
    ((p.product q).image (fun zw : ℕ × ℕ => zw.1 + zw.2)).mass y =
        ∑' zw, f zw := by
      rw [image_mass]
      apply tsum_congr
      intro zw
      by_cases h : zw.1 + zw.2 = y <;>
        simp only [f, h, if_true, if_false, product_mass]
    _ = ∑' w, ∑' z, f (z, w) := hs.tsum_prod.trans hs.tsum_comm.symm
    _ ≤ ∑' w, a * q.mass w :=
      Summable.tsum_le_tsum hf hs.prod_symm.prod (q.sum.summable.mul_left a)
    _ = a := by rw [q.sum.summable.tsum_mul_left, q.sum.tsum_eq, mul_one]

end DiscreteDistribution

/-- The remainder marginal is formed from the same joint distribution. -/
def remainderLaw {k : ℕ} (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ)))
    (i : Fin k) : DiscreteDistribution ℕ := G.image (fun zw => zw.2 i)

def additivePath {k : ℕ} (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ))) :
    DiscreteDistribution (Fin k → ℕ) := G.image (fun zw i => zw.1 i + zw.2 i)

def additiveReference {k : ℕ} (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ)))
    (Z : Fin k → DiscreteDistribution ℕ) (i : Fin k) : DiscreteDistribution ℕ :=
  ((Z i).product (remainderLaw G i)).image (fun zw => zw.1 + zw.2)

theorem remainder_law_support {k w : ℕ}
    (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ)))
    (htraeger : ∀ zw, G.mass zw ≠ 0 → ∀ i, zw.2 i ≤ w)
    (i : Fin k) (j : ℕ) (hj : w < j) : (remainderLaw G i).mass j = 0 := by
  by_contra h
  obtain ⟨zw, hz, hG⟩ :=
    (DiscreteDistribution.image_mass_ne_zero_iff G (fun zw => zw.2 i) j).mp h
  have hw := htraeger zw hG i
  omega

/-- A purely algebraic construction of the S-B data. Independence of
the Z vector is the sole probabilistic input to this construction. -/
def budgetDataFromAdditive {k : ℕ}
    (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ)))
    (Z : Fin k → DiscreteDistribution ℕ)
    (hZ : ∀ z, (∑' w, G.mass (z, w)) = ∏ i, (Z i).mass (z i))
    (w : ℕ) (htraeger : ∀ zw, G.mass zw ≠ 0 → ∀ i, zw.2 i ≤ w) : BudgetData k where
  shared := G
  Z := Z
  W := remainderLaw G
  X := additivePath G
  q := additiveReference G Z
  f := fun _ z w => z + w
  injective := fun _ _ _ _ h => Nat.add_right_cancel h
  zIndependent := hZ
  W_marginal := by
    intro i j
    unfold remainderLaw
    rw [DiscreteDistribution.image_mass]
    apply tsum_congr
    intro zw
    by_cases h : zw.2 i = j <;> simp only [h, if_true, if_false]
  xImage := by
    intro x
    unfold additivePath
    rw [DiscreteDistribution.image_mass]
    apply tsum_congr
    intro zw
    simp only [funext_iff]
  qImage := by
    intro i j
    unfold additiveReference
    rw [DiscreteDistribution.image_mass]
    apply tsum_congr
    intro zw
    by_cases h : zw.1 + zw.2 = j <;>
      simp only [h, if_true, if_false, DiscreteDistribution.product_mass]
  wEntropyFinite := fun i =>
    ((remainderLaw G i).entropy_has_finite_support w
      (remainder_law_support G htraeger i)).summable

/-- Absolute continuity of the raw path with respect to the additive
reference marginals, established before finite list projection. -/
theorem budget_data_from_additive_raw_ac {k : ℕ}
    (G : DiscreteDistribution ((Fin k → ℕ) × (Fin k → ℕ)))
    (Z : Fin k → DiscreteDistribution ℕ)
    (hZ : ∀ z, (∑' w, G.mass (z, w)) = ∏ i, (Z i).mass (z i))
    (x : Fin k → ℕ) (hx : (additivePath G).mass x ≠ 0)
    (i : Fin k) : (additiveReference G Z i).mass (x i) ≠ 0 := by
  obtain ⟨zw, hzx, hG⟩ := (DiscreteDistribution.image_mass_ne_zero_iff
    G (fun zw i => zw.1 i + zw.2 i) x).mp hx
  have hZm : (G.image Prod.fst).mass zw.1 ≠ 0 :=
    (DiscreteDistribution.image_mass_ne_zero_iff G Prod.fst zw.1).mpr ⟨zw, rfl, hG⟩
  rw [DiscreteDistribution.image_fst_mass, hZ] at hZm
  have hZi : (Z i).mass (zw.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hZm i (mem_univ _)
  have hWi : (remainderLaw G i).mass (zw.2 i) ≠ 0 :=
    (DiscreteDistribution.image_mass_ne_zero_iff G (fun zw => zw.2 i) (zw.2 i)).mpr
      ⟨zw, rfl, hG⟩
  apply (DiscreteDistribution.image_mass_ne_zero_iff
    ((Z i).product (remainderLaw G i)) (fun zw => zw.1 + zw.2) (x i)).mpr
  exact ⟨(zw.1 i, zw.2 i), congrFun hzx i, mul_ne_zero hZi hWi⟩

namespace PaperArray

open PaperParameter

/-- Candidates retain their natural shift values without renumbering. -/
def offsetEquivFin (Y : ℝ) : Offset Y ≃ Fin (k Y) where
  toFun t := ⟨t.val, mem_range.mp t.property⟩
  invFun i := ⟨i.val, mem_range.mpr i.isLt⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def poissonPathEquiv (Y : ℝ) : (Offset Y → ℕ) ≃ (Fin (k Y) → ℕ) where
  toFun z i := z ((offsetEquivFin Y).symm i)
  invFun z t := z (offsetEquivFin Y t)
  left_inv := by intro z; funext t; rfl
  right_inv := by intro z; funext i; rfl

/-- Only the remainder is masked. The entire Z field remains independent. -/
def remainderPath (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : ℕ :=
  if read Y η gut s i.val then remainderCount Y n i.val else 0

theorem remainder_path_le (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : remainderPath Y η gut s n i ≤ w Y := by
  unfold remainderPath
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

theorem remainder_path_zero (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (i : Fin (k Y)) (hi : ¬read Y η gut s i.val) (n : ℕ) :
    remainderPath Y η gut s n i = 0 := by simp only [remainderPath, if_neg hi]

def modelShared (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) :
    DiscreteDistribution ((Fin (k Y) → ℕ) × (Fin (k Y) → ℕ)) :=
  K.law.image (fun nz => (poissonPathEquiv Y nz.2, remainderPath Y η gut s nz.1))

theorem poisson_mean_nonneg (Y : ℝ) : 0 ≤ poissonMean Y :=
  sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)

def modelZ (Y : ℝ) (_i : Fin (k Y)) : DiscreteDistribution ℕ :=
  poissonDistribution (poissonMean Y) (poisson_mean_nonneg Y)

theorem model_coupling_arith_image (Y : ℝ) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (n : ℕ) :
    (K.law.image Prod.fst).mass n = sampleWeight Y s n := by
  rw [DiscreteDistribution.image_fst_mass]
  exact K.arith_marginal n

theorem model_coupling_on_class (Y : ℝ) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (nz : ℕ × (Offset Y → ℕ))
    (hnz : K.law.mass nz ≠ 0) : nz.1 ∈ classSample Y s := by
  have hm : (K.law.image Prod.fst).mass nz.1 ≠ 0 :=
    (DiscreteDistribution.image_mass_ne_zero_iff K.law Prod.fst nz.1).mpr
      ⟨nz, rfl, hnz⟩
  rw [model_coupling_arith_image] at hm
  by_contra hn
  exact hm (by simp [sampleWeight, hn])

theorem model_shared_z (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (z : Fin (k Y) → ℕ) :
    (∑' w, (modelShared Y η gut s K).mass (z, w)) =
      ∏ i, (modelZ Y i).mass (z i) := by
  calc
    _ = ((modelShared Y η gut s K).image Prod.fst).mass z :=
      (DiscreteDistribution.image_fst_mass _ _).symm
    _ = (K.law.image (fun nz => poissonPathEquiv Y nz.2)).mass z :=
      DiscreteDistribution.image_composition_mass _ _ _ _
    _ = ((K.law.image Prod.snd).image (poissonPathEquiv Y)).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = (K.law.image Prod.snd).mass ((poissonPathEquiv Y).symm z) :=
      DiscreteDistribution.image_equiv_mass _ _ _
    _ = ∑' n, K.law.mass (n, (poissonPathEquiv Y).symm z) :=
      DiscreteDistribution.image_snd_mass _ _
    _ = ∏ t : Offset Y, poissonMass (poissonMean Y)
        ((poissonPathEquiv Y).symm z t) := K.poisson_marginal _
    _ = ∏ i, (modelZ Y i).mass (z i) :=
      Fintype.prod_equiv (offsetEquivFin Y) _ _ (fun _ => rfl)

theorem model_shared_support (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (zw : (Fin (k Y) → ℕ) × (Fin (k Y) → ℕ))
    (hzw : (modelShared Y η gut s K).mass zw ≠ 0) (i : Fin (k Y)) :
    zw.2 i ≤ w Y := by
  obtain ⟨nz, hnz, _⟩ := (DiscreteDistribution.image_mass_ne_zero_iff K.law
    (fun nz => (poissonPathEquiv Y nz.2, remainderPath Y η gut s nz.1)) zw).mp hzw
  rw [← hnz]
  exact remainder_path_le Y η gut s nz.1 i

/-- The model contract of Lemma supplies the S-B data without any
additional independence or entropy input.
-/
def budgetData (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) : BudgetData (k Y) :=
  budgetDataFromAdditive (modelShared Y η gut s K) (modelZ Y)
    (model_shared_z Y η gut s K) (w Y) (model_shared_support Y η gut s K)

theorem budget_data_raw_ac (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (x : Fin (k Y) → ℕ)
    (hx : (budgetData Y η gut s K).X.mass x ≠ 0) (i : Fin (k Y)) :
    ((budgetData Y η gut s K).q i).mass (x i) ≠ 0 :=
  budget_data_from_additive_raw_ac _ _ (model_shared_z Y η gut s K) x hx i

theorem budget_data_w_support (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (i : Fin (k Y)) (j : ℕ) (hj : w Y < j) :
    ((budgetData Y η gut s K).W i).mass j = 0 :=
  remainder_law_support _ (model_shared_support Y η gut s K) i j hj

theorem budget_data_x_image (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (x : Fin (k Y) → ℕ) :
    (budgetData Y η gut s K).X.mass x =
      (K.law.image (fun nz i => poissonPathEquiv Y nz.2 i +
        remainderPath Y η gut s nz.1 i)).mass x :=
  DiscreteDistribution.image_composition_mass _ _ _ _

theorem list_masked_remainder (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (n z : ℕ) :
    list Y η gut s i (z + remainderPath Y η gut s n i) =
      list Y η gut s i (z + remainderCount Y n i.val) := by
  by_cases hi : read Y η gut s i.val
  · simp only [remainderPath, if_pos hi]
  · rw [unread_list Y η gut s i hi, unread_list Y η gut s i hi]

theorem budget_data_w_image (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ModelCoupling Y s) (i : Fin (k Y)) (j : ℕ) :
    ((budgetData Y η gut s K).W i).mass j =
      (K.law.image (fun nz => remainderPath Y η gut s nz.1 i)).mass j :=
  DiscreteDistribution.image_composition_mass _ _ _ _

theorem budget_data_w_unread (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (i : Fin (k Y))
    (hi : ¬read Y η gut s i.val) (j : ℕ) :
    ((budgetData Y η gut s K).W i).mass j = if j = 0 then 1 else 0 := by
  rw [budget_data_w_image]
  have heq : (fun nz : ℕ × (Offset Y → ℕ) => remainderPath Y η gut s nz.1 i) =
      (fun _ => 0) := funext (fun nz => remainder_path_zero Y η gut s i hi nz.1)
  rw [heq]
  by_cases hj : j = 0 <;>
    simpa only [hj, if_true, if_false] using
      (DiscreteDistribution.image_constant K.law 0 j)

theorem budget_data_q_atom_le (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (a : ℝ)
    (ha : ∀ z, poissonMass (poissonMean Y) z ≤ a) (i : Fin (k Y)) (y : ℕ) :
    ((budgetData Y η gut s K).q i).mass y ≤ a :=
  DiscreteDistribution.additions_image_atom_le _ _ a ha y

/-- The concrete reading field from the model couplings of all initial classes. -/
def modelField (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  field Y η gut (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (fun s => budget_data_raw_ac Y η gut s (K s))

theorem model_field_is_list_projection (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    isListProjection (modelField Y η gut K)
      (fun s => (budgetData Y η gut s (K s)).X)
      (fun s => (budgetData Y η gut s (K s)).q) (list Y η gut) :=
  field_is_list_projection _ _ _ _ _ _

theorem model_field_geometry (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    Geometry (modelField Y η gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) := geometry Y η hη hdQ gut _ _ _

theorem model_field_intensity_le (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (modelField Y η gut K).b ≤ (I Y η : ℝ) / J Y η :=
  intensity_le Y η hη hdQ gut _ _ _

end PaperArray

end LambertDigits.Arithmetic.Model

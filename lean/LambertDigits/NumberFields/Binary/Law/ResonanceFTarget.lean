import LambertDigits.NumberFields.Binary.Law.ResonanceTargets
import LambertDigits.NumberFields.Binary.Law.ResonanceCentral
import LambertDigits.NumberFields.Galois.ResonanceExpectation

/-! # First moment of the actual class field

The predetermined source filter costs only landings that are also absent
from the unmarked field. All averages use the original coupling.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

private theorem ite_decider_eq {A : Type} (p : Prop) (hp hq : Decidable p) (x y : A) :
    @ite A p hp x y = @ite A p hq x y :=
  congrArg (fun h => @ite A p h x y) (Subsingleton.elim hp hq)

def sourcePreimage (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) : ℕ × ℕ :=
  PureLists.rawSource s.val i.val (physicalCell r C Y η a)

theorem sourceList_mem_iff_raw (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) (a : Fin (cellCount r C Y η)) :
    a ∈ sourceList d r C Y η good s i y ↔
      physicalCell r C Y η a ∈ PureLists.rawList r t (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val (kappa d Y s) (retained Y good s) i.val y :=
  mem_encode_list_iff _ _

theorem sourcePreimage_mem (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) {a : Fin (cellCount r C Y η)}
    (ha : a ∈ sourceList d r C Y η good s i y) :
    sourcePreimage r C Y η s i a ∈
      shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val :=
  PureLists.rawSource_mem (fun _ h => dilations_pos h)
    ((sourceList_mem_iff_raw d r C Y η good s i y a).mp ha)

theorem sourcePreimage_injOn (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    Set.InjOn (sourcePreimage r C Y η s i) (sourceList d r C Y η good s i y) := by
  intro a ha b hb hab
  have hraw := PureLists.rawSource_injOn (fun _ h => dilations_pos h)
    ((sourceList_mem_iff_raw d r C Y η good s i y a).mp ha)
    ((sourceList_mem_iff_raw d r C Y η good s i y b).mp hb) hab
  apply (cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y)).symm.injective
  exact Subtype.ext hraw

theorem target_sourceWeight (r C R γ P k₀ : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ)
    {a : Fin (cellCount r C Y η)} (ha : a ∈ sourceList d r C Y η good s i y) :
    (if keepClass d r C R γ Y η s i a then target d r C R γ P k₀ Y η s a else 0) =
      sourceWeight d r R γ P k₀ Y s (sourcePreimage r C Y η s i a) := by
  have hh := raw_target_sourceWeight d (R := R) (γ := γ) (P := P) (k := k₀) good s i.val y
    ((sourceList_mem_iff_raw d r C Y η good s i y a).mp ha)
  calc
    _ = (if d.unitMark (smallPartial Y s i.val / (physicalCell r C Y η a).1) ≠ 0 ∧
        d.unitMark (smallPartial Y s i.val / (physicalCell r C Y η a).1) % ((c ^ r) ^ R : ℕ) = γ then
      d.classTarget r R γ P k₀ (coverIndex (physicalCell r C Y η a).1 s.val)
        (physicalCell r C Y η a).2 else 0) := ite_decider_eq _ _ _ _ _
    _ = _ := hh

theorem list_weighted_loss (r C R γ P k₀ : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    let q := ∑ dj ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val,
        sourceWeight d r R γ P k₀ Y s dj
    let z := ∑ a ∈ ListFilter.list (sourceList d r C Y η good)
      (keepClass d r C R γ Y η) s i y, target d r C R γ P k₀ Y η s a
    0 ≤ q - z ∧ q - z ≤ (t : ℝ) / r *
      (((shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val i.val).card : ℝ) - (sourceList d r C Y η good s i y).card) := by
  dsimp only
  have ht : 0 < t := by have := d.one_le_t; omega
  have hh := PureLists.weighted_injection_loss (sourceList d r C Y η good s i y)
    (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val)
    (sourcePreimage r C Y η s i) (sourcePreimage_injOn d r C Y η good s i y)
    (fun _ ha => sourcePreimage_mem d r C Y η good s i y ha)
    (sourceWeight d r R γ P k₀ Y s)
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hr))
    (fun dj _ => (sourceWeight_bounds d r R γ P k₀ Y s dj).1)
    (fun dj _ => (sourceWeight_bounds d r R γ P k₀ Y s dj).2)
  have hz : (∑ a ∈ ListFilter.list (sourceList d r C Y η good)
      (keepClass d r C R γ Y η) s i y, target d r C R γ P k₀ Y η s a) =
      ∑ a ∈ sourceList d r C Y η good s i y,
        sourceWeight d r R γ P k₀ Y s (sourcePreimage r C Y η s i a) := by
    rw [ListFilter.list, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun a ha => target_sourceWeight d r C R γ P k₀ Y η good s i y ha)
  rwa [hz]

def sourceWeightSum (r C R γ P k₀ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) : ℝ :=
  ∑ dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y),
    sourceWeight d r R γ P k₀ Y s dj

def weightStatistic (r C R γ P k₀ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (x : Fin (k C Y) → Finset (Fin (cellCount r C Y η))) : ℝ :=
  ∑ i, ∑ a ∈ x i, target d r C R γ P k₀ Y η s a

def markedPath (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) (i : Fin (k C Y)) :=
  ListFilter.list (sourceList d r C Y η good) (keepClass d r C R γ Y η) s i (ys i)

theorem sourceWeightSum_bounds (r C R γ P k₀ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    0 ≤ sourceWeightSum d r C R γ P k₀ Y η s ∧
      sourceWeightSum d r C R γ P k₀ Y η s ≤
        (t : ℝ) / r * LambertDigits.Additive.Model.TameParameters.I C Y η := by
  constructor
  · exact sum_nonneg (fun dj _ => (sourceWeight_bounds d r R γ P k₀ Y s dj).1)
  · calc
      _ ≤ ∑ _dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y),
          (t : ℝ) / r := sum_le_sum (fun dj _ => (sourceWeight_bounds d r R γ P k₀ Y s dj).2)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_incidences,
          LambertDigits.Additive.Model.TameParameters.I, M, Nat.cast_mul]; ring

theorem path_weighted_loss (r C R γ P k₀ : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    0 ≤ sourceWeightSum d r C R γ P k₀ Y η s -
      weightStatistic d r C R γ P k₀ Y η s (markedPath d r C R γ Y η good s ys) ∧
    sourceWeightSum d r C R γ P k₀ Y η s -
      weightStatistic d r C R γ P k₀ Y η s (markedPath d r C R γ Y η good s ys) ≤
      (t : ℝ) / r * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) -
        hitsSum (fun i => sourceList d r C Y η good s i (ys i))) := by
  have hsource : (∑ i : Fin (k C Y), ∑ dj ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val,
        sourceWeight d r R γ P k₀ Y s dj) = sourceWeightSum d r C R γ P k₀ Y η s := by
    apply LambertDigits.Poisson.Hits.sum_fin_source_fibers_weighted
    intro dj hdj
    obtain ⟨ha, hj⟩ := mem_product.mp hdj
    exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
      (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
  have hcount : (∑ i : Fin (k C Y),
      ((shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val i.val).card : ℝ)) = LambertDigits.Additive.Model.TameParameters.I C Y η := by
    have hh := sum_fin_source_fibers
      (incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) s.val (k C Y)
      (fun dj hdj => (source_shift_lt (dilations_pos (mem_product.mp hdj).1)
        (dilations_le (mem_product.mp hdj).1)
        (mem_Icc.mp (mem_product.mp hdj).2).2 s.val).trans_le (Nat.le_succ _))
    rw [card_incidences] at hh
    exact_mod_cast hh
  have h0 := sum_nonneg (s := univ) (fun i _ =>
    (list_weighted_loss d r C R γ P k₀ hr Y η good s i (ys i)).1)
  have h1 := sum_le_sum (s := univ) (fun i _ =>
    (list_weighted_loss d r C R γ P k₀ hr Y η good s i (ys i)).2)
  simp only [sum_sub_distrib, ← mul_sum, hsource, hcount] at h0 h1
  refine ⟨h0, ?_⟩
  simpa only [weightStatistic, markedPath, hitsSum, Nat.cast_sum] using h1

theorem path_weight_bounds (r C R γ P k₀ : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    0 ≤ weightStatistic d r C R γ P k₀ Y η s (markedPath d r C R γ Y η good s ys) ∧
      weightStatistic d r C R γ P k₀ Y η s (markedPath d r C R γ Y η good s ys) ≤
        (t : ℝ) / r * LambertDigits.Additive.Model.TameParameters.I C Y η := by
  constructor
  · exact sum_nonneg (fun i _ => sum_nonneg
      (fun a _ => (target_bounds d r C R γ P k₀ Y η s a).1))
  · have hh := (path_weighted_loss d r C R γ P k₀ hr Y η good s ys).1
    have hb := (sourceWeightSum_bounds d r C R γ P k₀ Y η s).2
    linarith

/-- Uniform first-moment error of the actual gcd source labels. -/
theorem sourceWeightSum_initial_error (r C R γ P k₀ : ℕ) (Y η : ℝ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (haQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hperiod : ∀ a ∈ words Y η, d.markPeriod r P k₀ ∣ Q Y / a) :
    |(∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d r C R γ P k₀ Y η s) -
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * d.classSquareMass r R γ P k₀| ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
        ((2 * LambertDigits.Binary.badTypeError P k₀) * ∑ φ ∈ range t, d.classRate r R γ φ P k₀) := by
  let A := incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
  have hsum : (∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d r C R γ P k₀ Y η s) =
      ∑ dj ∈ A, d.initialClippedClassWeightedMean Y r R γ P k₀ dj.1 dj.2 := by
    simp only [sourceWeightSum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro dj hdj
    have ha := (mem_product.mp hdj).1
    exact sourceWeight_initialMean d r R γ P k₀ Y (dilations_pos ha) (haQ _ ha) dj.2
  rw [hsum]
  have hcard : A.card = LambertDigits.Additive.Model.TameParameters.I C Y η := card_incidences _ _
  calc
    _ = |∑ dj ∈ A, (d.initialClippedClassWeightedMean Y r R γ P k₀ dj.1 dj.2 -
        d.classSquareMass r R γ P k₀)| := by simp [sum_sub_distrib, hcard]
    _ ≤ ∑ dj ∈ A, |d.initialClippedClassWeightedMean Y r R γ P k₀ dj.1 dj.2 -
        d.classSquareMass r R γ P k₀| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dj ∈ A, (2 * LambertDigits.Binary.badTypeError P k₀) *
        ∑ φ ∈ range t, d.classRate r R γ φ P k₀ := by
      apply sum_le_sum
      intro dj hdj
      have ha := (mem_product.mp hdj).1
      exact d.initialClippedClassWeightedMean_error Y (dilations_pos ha) (haQ _ ha)
        (hperiod _ ha) hS R γ dj.2
    _ = _ := by simp [hcard]

def modelMarkedPath (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) :=
  markedPath d r C R γ Y η good s (fun i => WeightedSourceModel.path Fin.val C Y nz.2 i +
    WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y
      (fun v => read C Y η good s v.val) nz.1 i)

/-- The finite field is exactly the pushforward of the unchanged coupling. -/
theorem field_expectation (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (s : Fin (Q Y))
    (f : (Fin (k C Y) → Finset (Fin (cellCount r C Y η))) → ℝ) :
    (field d r C R γ Y η good K).expectation s f =
      (K s).law.mean (fun nz => f (modelMarkedPath d r C R γ Y η good s nz)) := by
  have hP (x : Fin (k C Y) → Finset (Fin (cellCount r C Y η))) :
      (field d r C R γ Y η good K).P s x =
        ((K s).law.image (modelMarkedPath d r C R γ Y η good s)).mass x := by
    change ((((K s).law.image (fun nz =>
      (WeightedSourceModel.path Fin.val C Y nz.2, WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y
        (fun v => read C Y η good s v.val) nz.1))).image
        (fun zw i => zw.1 i + zw.2 i)).image
          (fun y => markedPath d r C R γ Y η good s y)).mass x = _
    rw [DiscreteDistribution.image_composition_mass,
      DiscreteDistribution.image_composition_mass]
    rfl
  unfold ReadField.expectation
  simp_rw [hP]
  exact DiscreteDistribution.mean_image_fintype _ _ _

theorem field_Ftarget (r C R γ P k₀ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R γ Y η good K).fTarget (target d r C R γ P k₀ Y η) =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => weightStatistic d r C R γ P k₀ Y η s
          (modelMarkedPath d r C R γ Y η good s nz)) := by
  rw [← LambertDigits.Poisson.Hits.arith_to_kernel_flambda, LambertDigits.Poisson.Hits.flambda_eq_incidence_mean]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * (field d r C R γ Y η good K).expectation s _ = _
  rw [field_expectation]
  rfl

/-- The entire first-moment loss is bounded by the unmarked missed mass. -/
theorem model_weighted_loss (r C R γ P k₀ : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : DataSourceModel.Coupling d C Y s) :
    0 ≤ sourceWeightSum d r C R γ P k₀ Y η s - K.law.mean
      (fun nz => weightStatistic d r C R γ P k₀ Y η s
        (modelMarkedPath d r C R γ Y η good s nz)) ∧
    sourceWeightSum d r C R γ P k₀ Y η s - K.law.mean
      (fun nz => weightStatistic d r C R γ P k₀ Y η s
        (modelMarkedPath d r C R γ Y η good s nz)) ≤
      (t : ℝ) / r * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) -
        K.law.mean (fun nz => hitsSum (PartiallyActiveField.modelPath d r C Y η good s nz))) := by
  apply mean_weighted_loss
  · exact K.law.mean_summable_of_bound _ ((t : ℝ) / r * LambertDigits.Additive.Model.TameParameters.I C Y η)
      (fun nz => (path_weight_bounds d r C R γ P k₀ hr Y η good s _).1)
      (fun nz => (path_weight_bounds d r C R γ P k₀ hr Y η good s _).2)
  · exact K.law.mean_summable_of_bound _ (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (fun nz => hits_sum_nonneg _) (fun nz => PartiallyActiveField.path_hits_le d r C Y η good s _)
  · intro nz
    exact path_weighted_loss d r C R γ P k₀ hr Y η good s _

#print axioms list_weighted_loss
#print axioms path_weighted_loss
#print axioms sourceWeightSum_initial_error
#print axioms field_Ftarget
#print axioms model_weighted_loss

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField

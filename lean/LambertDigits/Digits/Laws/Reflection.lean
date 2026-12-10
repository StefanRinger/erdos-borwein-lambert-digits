import LambertDigits.Digits.Laws.UniformDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.AddCircle

/-! # Signs, circle laws and digits of the absolute value

Paper Lemma 3.5 (`lem:res-digit-reflection`). The finite empirical
measures retain their position sets and weights unchanged. In particular,
original logarithmic weights are not silently renormalized.
-/

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- Canonical representative of a point of the unit additive circle. -/
def circleRep (z : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)

theorem circleRep_mem (z : UnitAddCircle) : circleRep z ∈ Ico (0 : ℝ) 1 := by
  simpa only [circleRep, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 z).property

@[simp] theorem coe_circleRep (z : UnitAddCircle) : (circleRep z : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

@[simp] theorem circleRep_coe (x : ℝ) : circleRep (x : UnitAddCircle) = Int.fract x := by
  simpa only [circleRep, div_one, mul_one] using
    (AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x)

theorem measurable_circleRep : Measurable circleRep := by
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem continuousAt_circleRep {z : UnitAddCircle} (hz : z ≠ 0) : ContinuousAt circleRep z := by
  exact continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (1 : ℝ) 0 hz)

theorem circleRep_neg (z : UnitAddCircle) : circleRep (-z) = Int.fract (-circleRep z) := by
  rw [← circleRep_coe, AddCircle.coe_neg, coe_circleRep]

/-- The exact circle point at position m; signs do not affect m or its phase. -/
def circleOrbit (B : ℕ) (α : ℝ) (m : ℕ) : UnitAddCircle :=
  ((B : ℝ)^m*α : ℝ)

@[simp] theorem circleOrbit_neg (B : ℕ) (α : ℝ) (m : ℕ) :
    circleOrbit B (-α) m = -circleOrbit B α m := by
  simp only [circleOrbit, mul_neg, AddCircle.coe_neg]

/-- Reflection of a finite circle measure. -/
def reflectedCircleLaw (ν : FiniteMeasure UnitAddCircle) : FiniteMeasure UnitAddCircle :=
  ν.map Neg.neg

def signedCircleLaw (α : ℝ) (ν : FiniteMeasure UnitAddCircle) : FiniteMeasure UnitAddCircle :=
  if 0 ≤ α then ν else reflectedCircleLaw ν

theorem continuous_reflectedCircleLaw : Continuous reflectedCircleLaw :=
  FiniteMeasure.continuous_map continuous_neg

theorem continuous_signedCircleLaw (α : ℝ) : Continuous (signedCircleLaw α) := by
  change Continuous (fun ν : FiniteMeasure UnitAddCircle =>
    if 0 ≤ α then ν else reflectedCircleLaw ν)
  by_cases h : 0 ≤ α
  · simp only [if_pos h]
    convert (continuous_id : Continuous (id :
      FiniteMeasure UnitAddCircle → FiniteMeasure UnitAddCircle)) using 1
    funext ν
    rfl
  · simpa only [if_neg h] using continuous_reflectedCircleLaw

theorem reflectedCircleLaw_involutive : Function.Involutive reflectedCircleLaw := by
  intro ν
  apply FiniteMeasure.toMeasure_injective
  change ((ν : Measure UnitAddCircle).map Neg.neg).map Neg.neg = ν
  rw [Measure.map_map measurable_neg measurable_neg]
  have heq : (Neg.neg ∘ Neg.neg : UnitAddCircle → UnitAddCircle) = id := by
    funext z
    exact neg_neg z
  rw [heq]
  exact Measure.map_id

/-- A point mass, viewed as a finite measure so that arbitrary original weights are allowed. -/
def circlePointMass (z : UnitAddCircle) : FiniteMeasure UnitAddCircle :=
  ⟨Measure.dirac z, inferInstance⟩

@[simp] theorem map_circlePointMass_neg (z : UnitAddCircle) :
    (circlePointMass z).map Neg.neg = circlePointMass (-z) := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_dirac z

/-- General finite empirical measure. Weights are unchanged by reflection. -/
def weightedCircleEmpirical (B : ℕ) (α : ℝ) (s : Finset ℕ) (w : ℕ → ℝ≥0) :
    FiniteMeasure UnitAddCircle :=
  ∑ m ∈ s, w m • circlePointMass (circleOrbit B α m)

theorem reflected_weightedCircleEmpirical (B : ℕ) (α : ℝ) (s : Finset ℕ) (w : ℕ → ℝ≥0) :
    reflectedCircleLaw (weightedCircleEmpirical B α s w) =
      weightedCircleEmpirical B (-α) s w := by
  change (FiniteMeasure.mapHom (measurable_neg : Measurable (Neg.neg : UnitAddCircle → _)))
    (∑ m ∈ s, w m • circlePointMass (circleOrbit B α m)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro m hm
  change (w m • circlePointMass (circleOrbit B α m)).map Neg.neg = _
  rw [FiniteMeasure.map_smul (w m) measurable_neg.aemeasurable,
    map_circlePointMass_neg, circleOrbit_neg]

theorem weightedCircleEmpirical_abs (B : ℕ) (α : ℝ) (s : Finset ℕ) (w : ℕ → ℝ≥0) :
    weightedCircleEmpirical B |α| s w = signedCircleLaw α (weightedCircleEmpirical B α s w) := by
  by_cases h : 0 ≤ α
  · simp only [abs_of_nonneg h, signedCircleLaw, if_pos h]
  · rw [abs_of_neg (lt_of_not_ge h), signedCircleLaw, if_neg h,
      reflected_weightedCircleEmpirical]

/-- Weak convergence passes to the absolute-value orbit for any index filter,
position sets and original nonnegative weights (ordinary, phase-restricted or logarithmic). -/
theorem weightedCircleEmpirical_abs_tendsto {ι : Type*} {L : Filter ι}
    (B : ℕ) (α : ℝ) (s : ι → Finset ℕ) (w : ι → ℕ → ℝ≥0)
    {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (fun i => weightedCircleEmpirical B α (s i) (w i)) L (𝓝 ν)) :
    Tendsto (fun i => weightedCircleEmpirical B |α| (s i) (w i)) L
      (𝓝 (signedCircleLaw α ν)) := by
  simpa only [weightedCircleEmpirical_abs, Function.comp_def] using
    ((continuous_signedCircleLaw α).tendsto ν).comp h

/-- Reflection preserves the absence of point atoms. -/
theorem nullSingletonClass_reflected (ν : Measure UnitAddCircle) [NullSingletonClass ν] :
    NullSingletonClass (ν.map Neg.neg) := by
  constructor
  intro z
  rw [Measure.map_apply measurable_neg (measurableSet_singleton z)]
  have hpre : (Neg.neg : UnitAddCircle → UnitAddCircle) ⁻¹' {z} = {-z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
  rw [hpre, measure_singleton]

/-- Circle Lebesgue measure is unchanged by reflection. -/
theorem reflected_circle_volume :
    (volume : Measure UnitAddCircle).map Neg.neg = volume :=
  Measure.map_neg_eq_self volume

/-- Characters in the same sign convention as the finite hit tests. -/
def circlePhase (k : ℤ) (z : UnitAddCircle) : ℂ := phaseChar ((k : ℝ)*circleRep z)

@[simp] theorem circlePhase_coe (k : ℤ) (x : ℝ) :
    circlePhase k (x : UnitAddCircle) = phaseChar ((k : ℝ)*x) := by
  rw [circlePhase, circleRep_coe, phaseChar_int_mul_fract]

theorem continuous_circlePhase (k : ℤ) : Continuous (circlePhase k) := by
  change Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ => phaseChar ((k : ℝ)*x)))
  apply AddCircle.liftIco_continuous
  · simp only [mul_zero, zero_add, mul_one, phaseChar_zero, phaseChar_intCast]
  · exact (continuous_phaseChar.comp (continuous_const.mul continuous_id)).continuousOn

@[simp] theorem norm_circlePhase (k : ℤ) (z : UnitAddCircle) : ‖circlePhase k z‖ = 1 :=
  norm_phaseChar _

theorem phaseChar_neg_eq_conj (x : ℝ) : phaseChar (-x) = star (phaseChar x) := by
  unfold phaseChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem circlePhase_neg (k : ℤ) (z : UnitAddCircle) :
    circlePhase k (-z) = circlePhase (-k) z := by
  rw [circlePhase, circleRep_neg, phaseChar_int_mul_fract, circlePhase]
  congr 1
  push_cast
  ring

theorem circlePhase_neg_frequency (k : ℤ) (z : UnitAddCircle) :
    circlePhase (-k) z = star (circlePhase k z) := by
  rw [circlePhase, circlePhase, Int.cast_neg, neg_mul, phaseChar_neg_eq_conj]

def circleFourier (ν : Measure UnitAddCircle) (k : ℤ) : ℂ := ∫ z, circlePhase k z ∂ν

theorem circleFourier_reflected (ν : Measure UnitAddCircle) (k : ℤ) :
    circleFourier (ν.map Neg.neg) k = circleFourier ν (-k) := by
  rw [circleFourier, integral_map measurable_neg.aemeasurable
    (continuous_circlePhase k).aestronglyMeasurable]
  simp only [circlePhase_neg, circleFourier]

theorem circleFourier_neg_eq_conj (ν : Measure UnitAddCircle) (k : ℤ) :
    circleFourier ν (-k) = star (circleFourier ν k) := by
  simp only [circleFourier, circlePhase_neg_frequency]
  exact integral_conj

end
end LambertDigits.Digits.Laws

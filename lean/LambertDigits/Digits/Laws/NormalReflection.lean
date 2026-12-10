import LambertDigits.Digits.Laws.LogCircle

/-! # Normality and signs

Lemma: for every base B ≥ 2, normality is invariant under negation
and absolute value. The proof uses the ordinary empirical circle
measures with their original weights 1/N, not an alternative definition
of normality.
-/

open Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Digits.Laws

noncomputable section

/-- Ordinary empirical law with exactly the positions `m < N` and weights `1/N`. -/
def naturalCircleEmpirical (B : ℕ) (α : ℝ) (N : ℕ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (range N) (fun _ => (N : ℝ≥0)⁻¹)

theorem circleFourier_naturalCircleEmpirical (B : ℕ) (α : ℝ) (N : ℕ) (k : ℤ) :
    circleFourier (naturalCircleEmpirical B α N) k =
      cesaroMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ)^m*α))) N := by
  rw [naturalCircleEmpirical, circleFourier_weightedCircleEmpirical]
  unfold cesaroMean
  rw [sum_div]
  apply sum_congr rfl
  intro m hm
  simp only [NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv]
  ring

theorem circleFourier_circleLebesgue_zero : circleFourier circleLebesgue 0 = 1 := by
  simp only [circleFourier, circlePhase, Int.cast_zero, zero_mul, phaseChar_zero]
  change (∫ z : UnitAddCircle, (1 : ℂ)) = 1
  rw [integral_const]
  simp [Measure.real]

theorem circleFourier_circleLebesgue_nonzero {k : ℤ} (hk : k ≠ 0) :
    circleFourier circleLebesgue k = 0 := by
  change (∫ z : UnitAddCircle, circlePhase k z) = 0
  simp only [← fourier_eq_circlePhase]
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk (by norm_num))

instance circleLebesgue_nullSingletonClass :
    NullSingletonClass (circleLebesgue : Measure UnitAddCircle) := by
  constructor
  intro z
  change (volume : Measure UnitAddCircle) {z} = 0
  simpa using AddCircle.volume_closedBall (1 : ℝ) (x := z) (0 : ℝ)

/-- Ordinary normality forces convergence of the complete empirical circle law. -/
theorem naturalCircleEmpirical_tendsto_of_isNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) :
    Tendsto (naturalCircleEmpirical B α) atTop (𝓝 circleLebesgue) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  by_cases hk : k = 0
  · subst k
    rw [circleFourier_circleLebesgue_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [circleFourier_naturalCircleEmpirical, cesaroMean, Int.cast_zero, zero_mul,
      phaseChar_zero, sum_const, card_range, nsmul_eq_mul, mul_one, div_self hN0]
  · rw [circleFourier_circleLebesgue_nonzero hk]
    simpa only [circleFourier_naturalCircleEmpirical, cesaroMean] using
      normal_fourier_cesaro hB hα hk

/-- Evaluation of a word cylinder is precisely its ordinary word frequency. -/
theorem naturalCircleEmpirical_apply_word {B : ℕ} (hB : 0 < B)
    (r v : ℕ) (α : ℝ) (N : ℕ) :
    (naturalCircleEmpirical B α N
      (circleCylinder ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)) : ℝ) =
      (((range N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v)).card : ℝ) / N := by
  rw [naturalCircleEmpirical, weightedCircleEmpirical_apply_word hB]
  simp only [sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
    div_eq_mul_inv]

/-- Weak convergence to an atomless circle law gives each ordinary canonical word frequency. -/
theorem naturalWordFrequency_tendsto_of_circle_limit {B : ℕ} (hB : 0 < B) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (naturalCircleEmpirical B α) atTop (𝓝 ν)) (r v : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v)).card : ℝ) / N)
      atTop (𝓝 (ν (circleCylinder ((v : ℝ)/(B : ℝ)^r)
        (((v : ℝ)+1)/(B : ℝ)^r)) : ℝ)) := by
  have hc := circleCylinder_tendsto h ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)
  have hr := NNReal.continuous_coe.tendsto _ |>.comp hc
  simpa only [Function.comp_def, naturalCircleEmpirical_apply_word hB] using hr

theorem reflected_naturalCircleEmpirical (B : ℕ) (α : ℝ) (N : ℕ) :
    reflectedCircleLaw (naturalCircleEmpirical B α N) =
      naturalCircleEmpirical B (-α) N :=
  reflected_weightedCircleEmpirical B α (range N) (fun _ => (N : ℝ≥0)⁻¹)

/-- The usual canonical normality predicate is invariant under changing the sign. -/
theorem isNormal_neg {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (hα : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α) : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (-α) := by
  have hpos : 0 < B := by omega
  have hw := naturalCircleEmpirical_tendsto_of_isNormal hB hα
  have hn : Tendsto (naturalCircleEmpirical B (-α)) atTop (𝓝 circleLebesgue) := by
    have hh := continuous_reflectedCircleLaw.tendsto circleLebesgue |>.comp hw
    simpa only [Function.comp_def, reflected_naturalCircleEmpirical,
      reflectedCircleLaw_circleLebesgue] using hh
  intro r v hv
  have hp := naturalWordFrequency_tendsto_of_circle_limit hpos α hw r v
  have hm := naturalWordFrequency_tendsto_of_circle_limit hpos (-α) hn r v
  have heq := tendsto_nhds_unique hp (hα r v hv)
  rwa [heq] at hm

theorem isNormal_neg_iff {B : ℕ} (hB : 2 ≤ B) (α : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (-α) ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α := by
  constructor
  · intro h
    simpa only [neg_neg] using isNormal_neg hB h
  · exact isNormal_neg hB

/-- Literal endpoint of Lemma, using the existing base definition without modification.
-/
theorem isNormal_abs_iff {B : ℕ} (hB : 2 ≤ B) (α : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B |α| ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α := by
  by_cases hα : 0 ≤ α
  · rw [abs_of_nonneg hα]
  · rw [abs_of_neg (lt_of_not_ge hα)]
    exact isNormal_neg_iff hB α

theorem not_isNormal_abs_iff {B : ℕ} (hB : 2 ≤ B) (α : ℝ) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B |α| ↔ ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α :=
  not_congr (isNormal_abs_iff hB α)

end
end LambertDigits.Digits.Laws

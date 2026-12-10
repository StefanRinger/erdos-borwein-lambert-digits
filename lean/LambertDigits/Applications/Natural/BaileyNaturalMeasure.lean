import LambertDigits.Digits.Laws.ReflectionWords
import LambertDigits.Resonance.Natural.PrefixProbability

/-! Natural empirical measures for the Bailey--Crandall sequence. -/

noncomputable section
open Filter Finset MeasureTheory Set
open LambertDigits.Digits.Laws
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Applications.Natural

/-- The actual positive-prefix empirical measure with weight 1/X. -/
def sequenceNaturalCircleEmpiricalReal (y : ℕ → ℝ) (X : ℝ) :
    FiniteMeasure UnitAddCircle :=
  ∑ m ∈ Icc 1 ⌊X⌋₊, Real.toNNReal (1 / X) • circlePointMass (y m : UnitAddCircle)

/-- Paper: cor:bailey-crandall (Corollary 3.18), exact Fourier normalization of ordinary empirical measures.
-/
theorem sequenceNaturalCircleEmpiricalRealFourier (y : ℕ → ℝ) {X : ℝ}
    (hX : 0 < X) (k : ℤ) :
    circleFourier (sequenceNaturalCircleEmpiricalReal y X) k =
      cesaroMeanReal (fun m => phaseChar ((k : ℝ) * y m)) X := by
  unfold circleFourier sequenceNaturalCircleEmpiricalReal
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · unfold cesaroMeanReal
    rw [sum_div]
    apply sum_congr rfl
    intro m hm
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    change (Real.toNNReal (1 / X) : ℝ) •
      (∫ z, circlePhase k z ∂Measure.dirac (y m : UnitAddCircle)) = _
    rw [integral_dirac, circlePhase_coe, Real.coe_toNNReal _ (by positivity)]
    simp only [Complex.real_smul]
    push_cast
    ring
  · intro m hm
    exact (BoundedContinuousFunction.mkOfCompact
      (⟨circlePhase k, continuous_circlePhase k⟩ : C(UnitAddCircle, ℂ))).integrable _

/-- Paper: cor:bailey-crandall (Corollary 3.18), the ordinary Fourier criterion on every real prefix.
-/
theorem sequenceNaturalCircleEmpiricalRealTendsto (y : ℕ → ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ, Tendsto (cesaroMeanReal (fun m => phaseChar ((k : ℝ) * y m)))
      atTop (𝓝 (circleFourier ν k))) :
    Tendsto (sequenceNaturalCircleEmpiricalReal y) atTop (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  apply (h k).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact (sequenceNaturalCircleEmpiricalRealFourier y hX k).symm

/-- Paper: cor:bailey-crandall (Corollary 3.18), ordinary counts are empirical masses.
-/
theorem sequenceNaturalCircleFrequencyEq (y : ℕ → ℝ) (E : Set UnitAddCircle)
    {X : ℝ} (hX : 0 < X) :
    (sequenceNaturalCircleEmpiricalReal y X E : ℝ) =
      LambertDigits.Correlation.Natural.natFrequencyReal (fun m => (y m : UnitAddCircle) ∈ E) X := by
  rw [sequenceNaturalCircleEmpiricalReal, finiteMeasure_finsetSum_apply]
  unfold LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  rw [NNReal.coe_sum]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_div]
  apply sum_congr rfl
  intro m hm
  rw [FiniteMeasure.smul_apply, circlePointMass_apply]
  by_cases hmem : (y m : UnitAddCircle) ∈ E
  · simp only [if_pos hmem, smul_eq_mul, mul_one]
    exact Real.coe_toNNReal _ (by positivity)
  · simp only [if_neg hmem, smul_eq_mul, mul_zero, NNReal.coe_zero, zero_div]

/-- Paper: cor:bailey-crandall (Corollary 3.18), every continuity set has its natural frequency.
-/
theorem sequenceNaturalCircleFrequencyTendsto (y : ℕ → ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (sequenceNaturalCircleEmpiricalReal y) atTop (𝓝 ν))
    {E : Set UnitAddCircle} (hE : (ν : Measure UnitAddCircle) (frontier E) = 0) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => (y m : UnitAddCircle) ∈ E))
      atTop (𝓝 (ν E : ℝ)) := by
  have he := finiteMeasure_tendsto_apply_of_null_frontier h hE
  have hr := NNReal.continuous_coe.tendsto _ |>.comp he
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact sequenceNaturalCircleFrequencyEq y E hX

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.sequenceNaturalCircleEmpiricalRealFourier
#print axioms LambertDigits.Applications.Natural.sequenceNaturalCircleEmpiricalRealTendsto
#print axioms LambertDigits.Applications.Natural.sequenceNaturalCircleFrequencyEq
#print axioms LambertDigits.Applications.Natural.sequenceNaturalCircleFrequencyTendsto

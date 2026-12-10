import LambertDigits.Digits.Laws.WordEndpoints

/-!
# Logarithmic distributions of arbitrary circle sequences and their rotation

The weights remain exactly 1 / (m log N); in particular, they are not
renormalized to a finite probability mass. This small extension of the
existing orbit API is needed for the Bailey–Crandall sequence.
-/

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Certificates
open LambertDigits.Digits.Laws

noncomputable section

def rotatedCircleLaw (a : ℝ) (ν : FiniteMeasure UnitAddCircle) :
    FiniteMeasure UnitAddCircle :=
  ν.map (fun z => (a : UnitAddCircle) + z)

theorem continuous_rotatedCircleLaw (a : ℝ) : Continuous (rotatedCircleLaw a) :=
  FiniteMeasure.continuous_map (by fun_prop :
    Continuous (fun z : UnitAddCircle => (a : UnitAddCircle) + z))

theorem circlePhase_add (k : ℤ) (z w : UnitAddCircle) :
    circlePhase k (z + w) = circlePhase k z * circlePhase k w := by
  rw [← coe_circleRep z, ← coe_circleRep w, ← AddCircle.coe_add]
  rw [circlePhase_coe, circlePhase_coe, circlePhase_coe, mul_add, phaseChar_add]

theorem circleFourier_rotatedCircleLaw (a : ℝ)
    (ν : FiniteMeasure UnitAddCircle) (k : ℤ) :
    circleFourier (rotatedCircleLaw a ν) k =
      phaseChar ((k : ℝ) * a) * circleFourier ν k := by
  have hm : Measurable (fun z : UnitAddCircle => (a : UnitAddCircle) + z) := by fun_prop
  rw [circleFourier, rotatedCircleLaw, FiniteMeasure.toMeasure_map,
    integral_map hm.aemeasurable
      (continuous_circlePhase k).aestronglyMeasurable]
  simp_rw [circlePhase_add, circlePhase_coe]
  exact integral_const_mul _ _

theorem nullSingletonClass_rotatedCircleLaw (a : ℝ)
    (ν : FiniteMeasure UnitAddCircle)
    [NullSingletonClass (ν : Measure UnitAddCircle)] :
    NullSingletonClass (rotatedCircleLaw a ν : Measure UnitAddCircle) := by
  constructor
  intro z
  change (ν : Measure UnitAddCircle).map (fun x => (a : UnitAddCircle) + x) {z} = 0
  have hm : Measurable (fun z : UnitAddCircle => (a : UnitAddCircle) + z) := by fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton z)]
  have hp : (fun x : UnitAddCircle => (a : UnitAddCircle) + x) ⁻¹' {z} =
      {z - (a : UnitAddCircle)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  rw [hp, measure_singleton]

def sequenceLogCircleEmpirical (y : ℕ → ℝ) (N : ℕ) :
    FiniteMeasure UnitAddCircle :=
  ∑ m ∈ Finset.Icc 1 N, logCircleWeight N m • circlePointMass (y m : UnitAddCircle)

theorem sequenceLogCircleEmpirical_fourier (y : ℕ → ℝ) {N : ℕ}
    (hN : 2 ≤ N) (k : ℤ) :
    circleFourier (sequenceLogCircleEmpirical y N) k =
      logMean (fun m => phaseChar ((k : ℝ) * y m)) N := by
  unfold circleFourier sequenceLogCircleEmpirical
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · unfold logMean
    rw [sum_div]
    apply sum_congr rfl
    intro m hm
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    change (logCircleWeight N m : ℝ) •
      (∫ z, circlePhase k z ∂Measure.dirac (y m : UnitAddCircle)) = _
    rw [integral_dirac, circlePhase_coe, logCircleWeight_coe hN]
    simp only [Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    exact (BoundedContinuousFunction.mkOfCompact
      (⟨circlePhase k, continuous_circlePhase k⟩ : C(UnitAddCircle, ℂ))).integrable _

theorem sequenceLogCircleEmpirical_tendsto_of_fourier (y : ℕ → ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ,
      Tendsto (logMean (fun m => phaseChar ((k : ℝ) * y m)))
        atTop (𝓝 (circleFourier ν k))) :
    Tendsto (sequenceLogCircleEmpirical y) atTop (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  apply (h k).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (sequenceLogCircleEmpirical_fourier y hN k).symm

def sequenceLogCircleFrequency (y : ℕ → ℝ) (E : Set UnitAddCircle) (N : ℕ) : ℝ :=
  (∑ m ∈ (Finset.Icc 1 N).filter (fun m => (y m : UnitAddCircle) ∈ E), (1 : ℝ) / m) /
    Real.log (N : ℝ)

def sequenceLogCircleFrequencyReal (y : ℕ → ℝ) (E : Set UnitAddCircle) (X : ℝ) : ℝ :=
  (∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => (y m : UnitAddCircle) ∈ E), (1 : ℝ) / m) /
    Real.log X

theorem sequenceLogCircleFrequency_eq_empirical (y : ℕ → ℝ)
    (E : Set UnitAddCircle) {N : ℕ} (hN : 2 ≤ N) :
    (sequenceLogCircleEmpirical y N E : ℝ) = sequenceLogCircleFrequency y E N := by
  rw [sequenceLogCircleEmpirical, finiteMeasure_finsetSum_apply]
  unfold sequenceLogCircleFrequency
  rw [NNReal.coe_sum, sum_filter, sum_div]
  apply sum_congr rfl
  intro m hm
  rw [FiniteMeasure.smul_apply, circlePointMass_apply]
  by_cases hmem : (y m : UnitAddCircle) ∈ E
  · simp only [if_pos hmem, smul_eq_mul, mul_one, logCircleWeight_coe hN, div_div]
  · simp only [if_neg hmem, smul_eq_mul, mul_zero, NNReal.coe_zero, zero_div]

theorem sequenceLogCircleFrequency_tendsto
    (y : ℕ → ℝ) {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (sequenceLogCircleEmpirical y) atTop (𝓝 ν))
    {E : Set UnitAddCircle} (hE : (ν : Measure UnitAddCircle) (frontier E) = 0) :
    Tendsto (sequenceLogCircleFrequency y E) atTop (𝓝 (ν E : ℝ)) := by
  have he := finiteMeasure_tendsto_apply_of_null_frontier h hE
  have hr := NNReal.continuous_coe.tendsto _ |>.comp he
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact sequenceLogCircleFrequency_eq_empirical y E hN

theorem sequenceLogCircleFrequencyReal_tendsto_of_nat
    (y : ℕ → ℝ) (E : Set UnitAddCircle) {b : ℝ}
    (h : Tendsto (sequenceLogCircleFrequency y E) atTop (𝓝 b)) :
    Tendsto (sequenceLogCircleFrequencyReal y E) atTop (𝓝 b) := by
  let a : ℕ → ℂ := fun m => if (y m : UnitAddCircle) ∈ E then 1 else 0
  have hn (N : ℕ) : logMean a N = (sequenceLogCircleFrequency y E N : ℂ) := by
    unfold logMean sequenceLogCircleFrequency
    push_cast
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro m hm
    simp only [a]
    split_ifs <;> simp
  have hr (X : ℝ) : logMeanReal a X = (sequenceLogCircleFrequencyReal y E X : ℂ) := by
    unfold logMeanReal sequenceLogCircleFrequencyReal
    push_cast
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro m hm
    simp only [a]
    split_ifs <;> simp
  have hc := (Complex.continuous_ofReal.tendsto b).comp h
  have hnat : Tendsto (logMean a) atTop (𝓝 (b : ℂ)) := by
    have heq : logMean a = fun N => (sequenceLogCircleFrequency y E N : ℂ) := funext hn
    rw [heq]
    exact hc
  have hreal := logMeanReal_tendsto_iff.2 hnat
  have hre := (Complex.continuous_re.tendsto (b : ℂ)).comp hreal
  simpa only [Function.comp_def, hr, Complex.ofReal_re] using hre

theorem sequenceLogCircleFrequencyReal_tendsto
    (y : ℕ → ℝ) {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (sequenceLogCircleEmpirical y) atTop (𝓝 ν))
    {E : Set UnitAddCircle} (hE : (ν : Measure UnitAddCircle) (frontier E) = 0) :
    Tendsto (sequenceLogCircleFrequencyReal y E) atTop (𝓝 (ν E : ℝ)) :=
  sequenceLogCircleFrequencyReal_tendsto_of_nat y E
    (sequenceLogCircleFrequency_tendsto y h hE)

end
end LambertDigits.Certificates

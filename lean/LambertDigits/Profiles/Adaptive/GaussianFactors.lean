import LambertDigits.Profiles.Adaptive.GaussianNonvanishing
import LambertDigits.Profiles.Adaptive.ExponentialGaussianMoment

/-! # The literal Gaussian factors and their entire extension

The product theorem consumes the true first absolute moment. The final
paper's exponential profile bound supplies that moment in the next adapter.
-/
noncomputable section
open Filter Set MeasureTheory Complex ProbabilityTheory
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def integerPhase (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((θ * (n : ℝ) : ℝ) : ℂ))

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def gaussianFactor (g : ℝ → ℤ) (θ t : ℝ) : ℂ :=
  ∫ x : ℝ, integerPhase θ (g (t + x)) ∂gaussianReal 0 1

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem integerPhaseNorm (θ : ℝ) (n : ℤ) : ‖integerPhase θ n‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem integerPhaseDistance (θ : ℝ) (n : ℤ) :
    ‖integerPhase θ n - 1‖ ≤ |θ| * |(n : ℝ)| := by
  simpa only [integerPhase, Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ * (n : ℝ)))

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem integerPhaseMeasurable {g : ℝ → ℤ} (hg : Monotone g) (θ : ℝ) :
    Measurable (fun x : ℝ => integerPhase θ (g x)) :=
  (continuous_of_discreteTopology : Continuous (integerPhase θ)).measurable.comp hg.measurable

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianConvolutionRealIntegral (u : ℝ → ℂ) (t : ℝ) :
    entireGaussianConvolution u (t : ℂ) = ∫ x : ℝ, u (t + x) ∂gaussianReal 0 1 := by
  calc
    entireGaussianConvolution u (t : ℂ) =
        ∫ x : ℝ, (gaussianPDFReal 0 1 (x - t) : ℂ) * u x := by
      unfold entireGaussianConvolution gaussianLaplaceTransform
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [gaussianLaplaceKernel, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
        Complex.ofReal_mul, Complex.ofReal_exp]
      have he : -(t : ℂ) ^ 2 / 2 + (((-x ^ 2 / 2 : ℝ) : ℂ) + (t : ℂ) * (x : ℂ)) =
          ((-(x - t) ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      calc
        _ = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-(t : ℂ) ^ 2 / 2) *
             Complex.exp (((-x ^ 2 / 2 : ℝ) : ℂ) + (t : ℂ) * (x : ℂ))) * u x := by ring
        _ = _ := by rw [← Complex.exp_add, he]
    _ = ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * u (t + x) := by
      rw [← integral_add_left_eq_self
        (fun x : ℝ => (gaussianPDFReal 0 1 (x - t) : ℂ) * u x) t]
      congr 1
      funext x
      simp only [add_sub_cancel_left]
    _ = _ := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
      rfl

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorEntireExtension (g : ℝ → ℤ) (θ t : ℝ) :
    entireGaussianConvolution (fun x => integerPhase θ (g x)) (t : ℂ) = gaussianFactor g θ t :=
  gaussianConvolutionRealIntegral _ _

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorEntire {g : ℝ → ℤ} (hg : Monotone g) (θ : ℝ) :
    AnalyticOnNhd ℂ (entireGaussianConvolution (fun x => integerPhase θ (g x))) Set.univ :=
  gaussianConvolutionEntire (integerPhaseMeasurable hg θ).aestronglyMeasurable
    (fun x => (integerPhaseNorm θ (g x)).le)

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorNotIdenticallyZero {g : ℝ → ℤ} (hg : Monotone g) (θ : ℝ) :
    ∃ z : ℂ, entireGaussianConvolution (fun x => integerPhase θ (g x)) z ≠ 0 := by
  have hc := hg.countable_not_continuousAt
  have hne : {x : ℝ | ¬ ContinuousAt g x} ≠ Set.univ := by
    intro heq
    exact Set.not_countable_univ (heq ▸ hc)
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hne
  have hx' : ContinuousAt g x := by simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] using hx
  apply gaussianConvolutionNonzero (integerPhaseMeasurable hg θ).aestronglyMeasurable
    (fun y => (integerPhaseNorm θ (g y)).le)
    ((continuous_of_discreteTopology : Continuous (integerPhase θ)).continuousAt.comp hx')
  exact Complex.exp_ne_zero _

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorsCommonShift {ι : Type*} [Countable ι]
    {g : ℝ → ℤ} (hg : Monotone g) (θ : ι → ℝ) :
    ∃ t : ℝ, ∀ i, gaussianFactor g (θ i) t ≠ 0 := by
  obtain ⟨t,ht⟩ := commonNonzeroRealShift
    (fun i => entireGaussianConvolution (fun x => integerPhase (θ i) (g x)))
    (fun i => gaussianFactorEntire hg (θ i))
    (fun i => gaussianFactorNotIdenticallyZero hg (θ i))
  refine ⟨t, fun i => ?_⟩
  simpa only [gaussianFactorEntireExtension] using ht i

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorIntegrable {g : ℝ → ℤ} (hg : Monotone g) (θ t : ℝ) :
    Integrable (fun x : ℝ => integerPhase θ (g (t + x))) (gaussianReal 0 1) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((integerPhaseMeasurable hg θ).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun x => (integerPhaseNorm θ (g (t + x))).le

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorDistance {g : ℝ → ℤ} (hg : Monotone g)
    (θ t : ℝ) (hint : Integrable (fun x : ℝ => (g (t + x) : ℝ)) (gaussianReal 0 1)) :
    ‖gaussianFactor g θ t - 1‖ ≤
      |θ| * ∫ x : ℝ, |(g (t + x) : ℝ)| ∂gaussianReal 0 1 := by
  have hp := gaussianFactorIntegrable hg θ t
  have hdiff : Integrable (fun x : ℝ => integerPhase θ (g (t + x)) - 1)
      (gaussianReal 0 1) := hp.sub (integrable_const _)
  calc
    ‖gaussianFactor g θ t - 1‖ =
        ‖∫ x : ℝ, (integerPhase θ (g (t + x)) - 1) ∂gaussianReal 0 1‖ := by
      rw [integral_sub hp (integrable_const (1 : ℂ))]
      simp [gaussianFactor]
    _ ≤ ∫ x : ℝ, ‖integerPhase θ (g (t + x)) - 1‖ ∂gaussianReal 0 1 :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |θ| * |(g (t + x) : ℝ)| ∂gaussianReal 0 1 :=
      integral_mono hdiff.norm (hint.abs.const_mul |θ|)
        (fun x => integerPhaseDistance θ (g (t + x)))
    _ = _ := integral_const_mul _ _

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianFactorProductPositive {ι : Type*} {g : ℝ → ℤ}
    (hg : Monotone g)
    (θ : ι → ℝ) (hsum : Summable fun i => |θ i|) (t : ℝ)
    (hint : Integrable (fun x : ℝ => (g (t + x) : ℝ)) (gaussianReal 0 1))
    (hne : ∀ i, gaussianFactor g (θ i) t ≠ 0) :
    Multipliable (fun i => gaussianFactor g (θ i) t) ∧
      0 < ∏' i, ‖gaussianFactor g (θ i) t‖ := by
  apply complexProductNormPositive _ hne
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => gaussianFactorDistance hg (θ i) t hint)
    (Summable.mul_right (∫ x : ℝ, |(g (t + x) : ℝ)| ∂gaussianReal 0 1) hsum)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.integerPhaseNorm
#print axioms LambertDigits.Profiles.Adaptive.integerPhaseDistance
#print axioms LambertDigits.Profiles.Adaptive.integerPhaseMeasurable
#print axioms LambertDigits.Profiles.Adaptive.gaussianConvolutionRealIntegral
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorEntireExtension
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorEntire
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorNotIdenticallyZero
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorsCommonShift
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorIntegrable
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorDistance
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorProductPositive

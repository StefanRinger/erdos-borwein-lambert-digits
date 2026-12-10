import LambertDigits.Probability.InitialMeasurable

/-!
# Square-root averages over an arbitrary initial probability space

Integrability is derived from the original integrable nonnegative quantity.
The Jensen bound follows by integrating a pointwise nonnegative square;
no second-moment assumption is added.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory
namespace LambertDigits.Probability
variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, the square root of a nonnegative integrable
function is also integrable. -/
theorem integrable_sqrt_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h0 : ∀ s, 0 ≤ f s) :
    Integrable (fun s => Real.sqrt (f s)) μ := by
  have hmeas : AEStronglyMeasurable (fun s => Real.sqrt (f s)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hbound (s : Ω) : ‖Real.sqrt (f s)‖ ≤ f s + 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs := Real.sq_sqrt (h0 s)
    have hv := sq_nonneg (Real.sqrt (f s) - 1)
    nlinarith [h0 s]
  exact (hf.add (integrable_const (1 : ℝ))).mono' hmeas
    (Filter.Eventually.of_forall hbound)

/-- The concave square-root estimate under the original initial law. -/
theorem integral_sqrt_le_sqrt_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h0 : ∀ s, 0 ≤ f s) :
    (∫ s, Real.sqrt (f s) ∂μ) ≤ Real.sqrt (∫ s, f s ∂μ) := by
  have hs := integrable_sqrt_nonneg μ hf h0
  let M : ℝ := ∫ s, Real.sqrt (f s) ∂μ
  have hleft : Integrable (fun s => (2 * M) * Real.sqrt (f s)) μ := hs.const_mul _
  have hright : Integrable (fun s => f s + M ^ 2) μ := hf.add (integrable_const _)
  have hpoint (s : Ω) : (2 * M) * Real.sqrt (f s) ≤ f s + M ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (f s) - M)
    have he := Real.sq_sqrt (h0 s)
    nlinarith
  have hint := integral_mono hleft hright hpoint
  rw [integral_const_mul, integral_add hf (integrable_const _)] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hm : M ^ 2 ≤ ∫ s, f s ∂μ := by
    change (2 * M) * M ≤ (∫ s, f s ∂μ) + M ^ 2 at hint
    nlinarith
  exact Real.le_sqrt_of_sq_le hm

#print axioms integrable_sqrt_nonneg
#print axioms integral_sqrt_le_sqrt_integral
end LambertDigits.Probability

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

public section
noncomputable section
open MeasureTheory

namespace LambertDigits.Correlation.Scale

theorem norm_iterated_integral_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SFinite ν]
    {f : ℝ → ℝ → ℂ} {B : ℝ} (hf : Integrable (Function.uncurry f) (μ.prod ν))
    (hμ : μ.real Set.univ = 1)
    (hB : ∀ᵐ θ ∂μ, ‖∫ u, f θ u ∂ν‖ ≤ B) :
    ‖∫ u, ∫ θ, f θ u ∂μ ∂ν‖ ≤ B := by
  rw [← integral_integral_swap hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _θ, B ∂μ := integral_mono_ae hf.integral_prod_left.norm (integrable_const B) hB
    _ = B := by simp only [integral_const, hμ, one_smul]

#check @norm_iterated_integral_le
#print axioms norm_iterated_integral_le
end LambertDigits.Correlation.Scale

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute value before scale integration, frequency integration afterwards

The measure-theoretic core of the integrated correlation estimate.
The theorems work with the integrated absolute correlation itself.
No frequency dependent good scales are selected.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace LambertDigits.Collision

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- The norm of the frequency integral, followed by scale integration, is
bounded by the frequency integral of the actual absolute scale correlation. -/
theorem integral_norm_frequency_le (f : α → β → ℂ)
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    (∫ u, ‖∫ θ, f θ u ∂μ‖ ∂ν) ≤ ∫ θ, ∫ u, ‖f θ u‖ ∂ν ∂μ := by
  calc
    (∫ u, ‖∫ θ, f θ u ∂μ‖ ∂ν) ≤
        ∫ u, ∫ θ, ‖f θ u‖ ∂μ ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        hf.integral_norm_prod_right
        (Filter.Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
    _ = ∫ θ, ∫ u, ‖f θ u‖ ∂ν ∂μ :=
      (integral_integral_swap hf.norm).symm

/-- Only after taking the absolute scale average is the uniform bound
from the imported theorem integrated over frequency. -/
theorem integral_norm_frequency_le_const [IsFiniteMeasure μ]
    (f : α → β → ℂ) (hf : Integrable (Function.uncurry f) (μ.prod ν))
    {B : ℝ} (hB : ∀ᵐ θ ∂μ, (∫ u, ‖f θ u‖ ∂ν) ≤ B) :
    (∫ u, ‖∫ θ, f θ u ∂μ‖ ∂ν) ≤ B * μ.real Set.univ := by
  calc
    _ ≤ ∫ θ, ∫ u, ‖f θ u‖ ∂ν ∂μ := integral_norm_frequency_le f hf
    _ ≤ ∫ _θ, B ∂μ := integral_mono_ae hf.integral_norm_prod_left (integrable_const B) hB
    _ = B * μ.real Set.univ := by simp [mul_comm]

/-- Finite summation over source gaps comes only after the absolute value
and both integrals. The frequency mass is explicitly retained. -/
theorem integral_norm_sum_frequency_le [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → α → β → ℂ)
    (hf : ∀ i ∈ s, Integrable (Function.uncurry (f i)) (μ.prod ν))
    {B : ℝ} (hB : ∀ i ∈ s, ∀ᵐ θ ∂μ, (∫ u, ‖f i θ u‖ ∂ν) ≤ B) :
    (∫ u, ‖∑ i ∈ s, ∫ θ, f i θ u ∂μ‖ ∂ν) ≤
      (s.card : ℝ) * B * μ.real Set.univ := by
  have hi (i : ι) (his : i ∈ s) :
      Integrable (fun u => ‖∫ θ, f i θ u ∂μ‖) ν :=
    (hf i his).integral_prod_right.norm
  calc
    _ ≤ ∫ u, ∑ i ∈ s, ‖∫ θ, f i θ u ∂μ‖ ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_finsetSum s hi)
        (Filter.Eventually.of_forall fun _ => norm_sum_le _ _)
    _ = ∑ i ∈ s, ∫ u, ‖∫ θ, f i θ u ∂μ‖ ∂ν := integral_finsetSum s hi
    _ ≤ ∑ _i ∈ s, B * μ.real Set.univ :=
      Finset.sum_le_sum fun i his => integral_norm_frequency_le_const (f i) (hf i his) (hB i his)
    _ = (s.card : ℝ) * B * μ.real Set.univ := by simp [mul_assoc]

end LambertDigits.Collision

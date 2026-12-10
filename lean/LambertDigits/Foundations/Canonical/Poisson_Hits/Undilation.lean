import LambertDigits.Foundations.Canonical.Poisson_Hits.Assumptions

/-! Two-sided undilation from the absolute error, without changing scales. -/

open Filter Finset
open scoped Topology

namespace LambertDigits.Poisson.Hits
noncomputable section

/-- Exact comparison of the two existing normalizations. -/
theorem kernel_scales_mean_eq_digits (a : ℕ → ℂ) {Y : ℝ} (hY : 0 ≤ Y) :
    LambertDigits.Probability.scalesMean a Y = LambertDigits.Digits.Laws.scaleMean a Y := by
  rw [LambertDigits.Probability.scales_mean_eq_ioc a hY]
  simp only [LambertDigits.Digits.Laws.scaleMean, Complex.real_smul, Complex.ofReal_inv,
    div_eq_mul_inv, mul_comm]

/-- Lemma: direct application of the established core theorem with
the filter of the prescribed real set of scales.
-/
theorem undilation_on (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (𝒴 : Set ℝ) (b : ℂ)
    (h : Tendsto (fun Y => LambertDigits.Probability.dilationError a
      (LambertDigits.Arithmetic.Model.PaperParameter.D Y) Y b) (atTop ⊓ 𝓟 𝒴) (𝓝 0)) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean a) (atTop ⊓ 𝓟 𝒴) (𝓝 b) := by
  have hY : Tendsto (fun Y : ℝ => Y) (atTop ⊓ 𝓟 𝒴) atTop :=
    tendsto_id.mono_left inf_le_left
  have hk := LambertDigits.Probability.dilation_absolute_limit a ha (fun Y : ℝ => Y)
    LambertDigits.Arithmetic.Model.PaperParameter.D b hY
    (Filter.Eventually.of_forall LambertDigits.Arithmetic.Model.PaperParameter.D_pos) h
  apply hk.congr'
  filter_upwards [hY.eventually (eventually_ge_atTop (0 : ℝ))] with Y hY0
  exact kernel_scales_mean_eq_digits a hY0

end
end LambertDigits.Poisson.Hits

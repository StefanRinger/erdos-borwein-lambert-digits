import LambertDigits.Additive.PowerPoissonMeans
import LambertDigits.Collision.PoissonDifference

/-! # Concentration of the literal single-Poisson law -/
noncomputable section
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual Poisson variable has centered second moment equal to its mean. -/
theorem singlePoissonVarianceHasSum (μ : ℝ) :
    HasSum (fun n : ℕ => poissonMass μ n*((n : ℝ)-μ)^2) μ := by
  have h := ((poisson_second_moment_has_sum μ).sub
    ((poisson_first_moment_has_sum μ).mul_left (2*μ))).add
      ((poisson_mass_has_sum μ).mul_left (μ^2))
  convert h using 1
  · funext n
    ring
  · ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the centered tail refers to the full, untruncated Poisson distribution. -/
def singlePoissonCenteredTail (μ h : ℝ) : ℝ :=
  ∑' n : ℕ, if h < |(n : ℝ)-μ| then poissonMass μ n else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the true centered Poisson tail is summable. -/
theorem singlePoissonCenteredTailSummable (μ h : ℝ) :
    Summable (fun n : ℕ => if h < |(n : ℝ)-μ| then poissonMass μ n else 0) := by
  convert (poisson_mass_has_sum μ).summable.indicator
    {n : ℕ | h < |(n : ℝ)-μ|} using 1 <;> rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
Chebyshev's bound follows from the actual Poisson variance, including μ=0. -/
theorem singlePoissonCenteredTailLe {μ h : ℝ} (hμ : 0≤μ) (hh : 0<h) :
    singlePoissonCenteredTail μ h ≤ μ/h^2 := by
  have hm := (singlePoissonVarianceHasSum μ).div_const (h^2)
  have hp (n : ℕ) :
      (if h < |(n : ℝ)-μ| then poissonMass μ n else 0) ≤
        (poissonMass μ n*((n : ℝ)-μ)^2)/h^2 := by
    split_ifs with hn
    · apply (le_div_iff₀ (sq_pos_of_pos hh)).mpr
      have hs : h^2≤((n : ℝ)-μ)^2 := by nlinarith [sq_abs ((n : ℝ)-μ)]
      exact mul_le_mul_of_nonneg_left hs (poisson_mass_nonneg hμ n)
    · exact div_nonneg (mul_nonneg (poisson_mass_nonneg hμ n) (sq_nonneg _)) (sq_nonneg _)
  exact ((singlePoissonCenteredTailSummable μ h).tsum_le_tsum hp hm.summable).trans_eq hm.tsum_eq

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
a small central bound and a fixed global bound control a genuine
single-Poisson expectation without a discarded source variable. -/
theorem singlePoissonMeanTwoBounds {μ h a B : ℝ} (hμ : 0≤μ)
    (ha : 0≤a) (F : ℕ → ℂ) (hglobal : ∀ n, ‖F n‖≤B)
    (hcentral : ∀ n : ℕ, |(n : ℝ)-μ|≤h → ‖F n‖≤a) :
    ‖singlePoissonMean μ F‖≤a+B*singlePoissonCenteredTail μ h := by
  have hs : HasSum (fun n : ℕ => poissonMass μ n*a+
      B*(if h < |(n : ℝ)-μ| then poissonMass μ n else 0))
      (a+B*singlePoissonCenteredTail μ h) := by
    simpa only [one_mul,singlePoissonCenteredTail] using
      ((poisson_mass_has_sum μ).mul_right a).add
        ((singlePoissonCenteredTailSummable μ h).hasSum.mul_left B)
  apply tsum_of_norm_bounded hs
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (poisson_mass_nonneg hμ n)]
  have hp := poisson_mass_nonneg hμ n
  split_ifs with hn
  · have hg := mul_le_mul_of_nonneg_left (hglobal n) hp
    nlinarith [mul_nonneg hp ha]
  · simp only [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (hcentral n (not_lt.mp hn)) hp

end LambertDigits.Additive

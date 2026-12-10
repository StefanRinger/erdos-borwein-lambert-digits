import LambertDigits.MultiValue.Model.Exponential.AdaptiveWeights

/-! # The uniform variance constant for the actual adaptive source

the quadratic sum of the actual class means is
bounded by a fixed multiple of the selected mean. All classes may have
zero mean except the eventual positive-share pivot.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- one fixed admissible C_Y for all adaptive choices.
-/
def varianceConstant : ℝ := (log d.K / log 2) ^ 2 / p.share

theorem varianceConstant_pos : 0 < p.varianceConstant := by
  have hK : 0 < log d.K := log_pos (by linarith [d.two_le_K])
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  exact div_pos (pow_pos (div_pos hK h2) 2) p.share_pos

/-- any subset of the true coordinates, in particular
all nonpivot coordinates, has the required uniform variance bound.
-/
theorem weighted_variance_bound_eventually :
    ∀ᶠ Y : ℕ in atTop, ∀ I : Finset (Fin rank),
      (∑ b ∈ I, p.classWeight Y b ^ 2 * d.classWindowMass (Y : ℝ) b) ≤
        p.varianceConstant * p.mean Y := by
  filter_upwards [p.mean_bounds_eventually,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.mu_bounds_eventually d.majorantModel]
    with Y hp htotal
  intro I
  have hsum : (∑ b ∈ I, p.classWeight Y b ^ 2 * d.classWindowMass (Y : ℝ) b) ≤
      ∑ b : Fin rank, p.classWeight Y b ^ 2 * d.classWindowMass (Y : ℝ) b := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ I)
    intro b _ _
    exact mul_nonneg (sq_nonneg _) (d.classWindowMass_nonneg _ _)
  have hfull : (∑ b : Fin rank, p.classWeight Y b ^ 2 * d.classWindowMass (Y : ℝ) b) ≤
      (log d.K / log 2) ^ 2 * d.activeWindowMass (Y : ℝ) := by
    calc
      _ ≤ ∑ b : Fin rank, (log d.K / log 2) ^ 2 * d.classWindowMass (Y : ℝ) b := by
        apply sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (p.classWeight_pos Y b).le (p.classWeight_le Y b) 2)
          (d.classWindowMass_nonneg _ _)
      _ = _ := by rw [← mul_sum, d.sum_classWindowMass]
  have htotal' : d.activeWindowMass (Y : ℝ) ≤ lambda d Y := htotal.2
  have hlower : lambda d Y ≤ p.mean Y / p.share :=
    (le_div_iff₀ p.share_pos).mpr (by nlinarith [hp.1])
  calc
    _ ≤ (log d.K / log 2) ^ 2 * d.activeWindowMass (Y : ℝ) := hsum.trans hfull
    _ ≤ (log d.K / log 2) ^ 2 * lambda d Y :=
      mul_le_mul_of_nonneg_left htotal' (sq_nonneg _)
    _ ≤ (log d.K / log 2) ^ 2 * (p.mean Y / p.share) :=
      mul_le_mul_of_nonneg_left hlower (sq_nonneg _)
    _ = _ := by unfold varianceConstant; ring

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

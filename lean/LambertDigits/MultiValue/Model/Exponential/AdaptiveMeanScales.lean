import LambertDigits.MultiValue.Model.Exponential.AdaptiveSelection
import LambertDigits.Normality.Divergence.Exponential.WindowScales

/-! # The complete multi-value mean fits in the literal word window

the mean includes all class means and all
actual outside centers. Its smallness is proved from the original
active scale, without assuming convergence of the adaptive class.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

include p in
theorem sum_center_le_lambda_eventually :
    ∀ᶠ Y in atTop,
      (∑ b : Fin rank, (MembershipParameters.center d Y b : ℝ)) ≤ lambda d Y := by
  filter_upwards [(MembershipParameters.sum_center_div_activeMass_tendsto_zero d).eventually_le_const
    (by norm_num : (0 : ℝ) < 1)] with Y hY
  have hmass : 0 < d.activeMass (Y : ℝ) := by linarith [d.activeMass_ge_two (Y : ℝ)]
  have h := (div_le_iff₀ hmass).mp hY
  change (∑ b : Fin rank, (MembershipParameters.center d Y b : ℝ)) ≤ d.activeMass (Y : ℝ)
  simpa only [one_mul] using h

theorem selection_totalMean_le_lambda_eventually (B : ℕ) (κ : ℝ) :
    ∀ᶠ Y in atTop,
      (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)) ≤
        (2 * (log d.K / log 2)) * lambda d Y := by
  filter_upwards [p.sum_center_le_lambda_eventually,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.mu_bounds_eventually d.majorantModel]
    with Y hc hmu
  rw [p.selection_totalMean_eq]
  have hw : 0 ≤ log d.K / log 2 := by
    exact div_nonneg (log_nonneg (by linarith [d.two_le_K]))
      (log_nonneg (by norm_num))
  have hs : (∑ b : Fin rank, p.classWeight Y b *
        (d.classWindowMass (Y : ℝ) b + (MembershipParameters.center d Y b : ℝ))) ≤
      (log d.K / log 2) *
        (d.activeWindowMass (Y : ℝ) + ∑ b : Fin rank, (MembershipParameters.center d Y b : ℝ)) := by
    calc
      _ ≤ ∑ b : Fin rank, (log d.K / log 2) *
          (d.classWindowMass (Y : ℝ) b + (MembershipParameters.center d Y b : ℝ)) := by
        apply sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_right (p.classWeight_le Y b)
        exact add_nonneg (d.classWindowMass_nonneg _ _)
          (by exact_mod_cast MembershipParameters.center_nonneg d Y b)
      _ = _ := by rw [← mul_sum, sum_add_distrib, d.sum_classWindowMass]
  have hm : d.activeWindowMass (Y : ℝ) ≤ lambda d Y := hmu.2
  exact hs.trans (by nlinarith)

theorem selection_totalMean_div_wordLength_tendsto_zero (B : ℕ) (κ : ℝ) :
    Tendsto (fun Y => (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)) /
      (d.wordLengthNat Y : ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => (2 * (log d.K / log 2)) *
      (lambda d Y / (d.wordLengthNat Y : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_div_ell_tendsto_zero
        d.majorantModel).const_mul (2 * (log d.K / log 2))
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    div_nonneg (p.selection_totalMean_nonneg B κ Y) (Nat.cast_nonneg _))) _ hu
  filter_upwards [p.selection_totalMean_le_lambda_eventually B κ] with Y hs
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (d.wordLengthNat Y) : (0 : ℝ) ≤ d.wordLengthNat Y)

theorem cellH_div_wordLength_tendsto_zero :
    Tendsto (fun Y => (p.cellH Y : ℝ) / (d.wordLengthNat Y : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun Y => by positivity)) _
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_div_ell_tendsto_zero d.majorantModel)
  filter_upwards [p.cellH_tendsto.eventually_ge_atTop 1, p.mean_bounds_eventually]
    with Y hH hm
  have hHr : (1 : ℝ) ≤ p.cellH Y := by exact_mod_cast hH
  have hs := p.cellH_sq_le_mean Y
  have hh : (p.cellH Y : ℝ) ≤ lambda d Y := by nlinarith [hm.2]
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

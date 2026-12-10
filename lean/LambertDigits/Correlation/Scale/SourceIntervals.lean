import LambertDigits.Correlation.Scale.HighFrequency
import LambertDigits.Foundations.Canonical.Collision.IntegratedTauDeviation
import LambertDigits.Collision.LowFrequencyClosure
import LambertDigits.Collision.LowFrequencyTauClosure
import LambertDigits.Sieve.Endpoints
import LambertDigits.Correlation.Scale.SourceBound

noncomputable section
open Filter MeasureTheory LambertDigits.Collision
open scoped Topology

namespace LambertDigits.Correlation.Scale

theorem minus_source_intervals (hH : LambertDigits.Correlation.Logarithmic.hStar) :
    smallSourceIntervals (fun u => LambertDigits.Arithmetic.Model.Cminus u - 1 / 2) := by
  apply source_intervals_from_high (high := highOmegaContribution)
    LambertDigits.Correlation.Logarithmic.integrableOn_inv_Icc LambertDigits.Correlation.Logarithmic.setIntegral_inv_Icc
  · intro U V hU
    refine (absolute_minus_integrable (b := V) hU).mono' ?_ ?_
    · exact ((measurable_Cminus.sub measurable_const).div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hpos : 0 < u := by linarith [hu.1]
      simp only [absoluteMinus, norm_div, Real.norm_eq_abs, abs_of_pos hpos, le_refl]
  · exact high_omega_contribution_div_integrable
  · intro ε hε
    have hl := low_frequency_minus_of_model LambertDigits.Sieve.model_lemma26_uniform
      (ε / 2) (by positivity)
    filter_upwards [hl, L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ),
      boundary_error_minus_tendsto.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))]
        with X hl hL hX hr
    intro u hu hXu
    have hu1 := (Real.one_le_sqrt.mpr hX).trans hu
    have hu0 : 0 < u := by linarith
    have h := real_distance_to_high (LambertDigits.Arithmetic.Model.Cminus u) (1 / 2)
      (deepOmegaContribution X u) (highOmegaContribution X u)
    rw [← full_omega_contribution_eq_deep_add_high hL, full_omega_contribution_eq_short_sum,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have hf := cminus_sub_full_minus_short_sum (X := X) hu0
    have hfar := far_minus_le hu1 hXu
    have hEnd := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ))
      (show 0 < Real.sqrt X by linarith [Real.one_le_sqrt.mpr hX]) hu
    have hLow := hl u hu hXu
    change boundaryErrorMinus X ≤ ε / 2 at hr
    simp only [boundaryErrorMinus] at hr
    push_cast at h
    linarith
  · exact fun _ hε => minus_high_frequency_signed hH hε

theorem tau_source_intervals (hH : LambertDigits.Correlation.Logarithmic.hStar) (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) : smallSourceIntervals
      (fun u => LambertDigits.Sieve.Shared.Ctau R γ u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2) := by
  let c : ℝ := (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2
  change smallSourceIntervals (fun u => LambertDigits.Sieve.Shared.Ctau R γ u - c)
  apply source_intervals_from_high (high := highTauContribution R γ)
    LambertDigits.Correlation.Logarithmic.integrableOn_inv_Icc LambertDigits.Correlation.Logarithmic.setIntegral_inv_Icc
  · intro U V hU
    refine (Ctau_abs_integrable R γ c (b := V) hU).mono' ?_ ?_
    · exact (((measurable_Ctau R γ).sub measurable_const).div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hpos : 0 < u := by linarith [hu.1]
      simp only [norm_div, Real.norm_eq_abs, abs_of_pos hpos, le_refl]
  · exact high_tau_contribution_div_integrable R γ
  · intro ε hε
    have hl := low_frequency_tau_of_model LambertDigits.Sieve.model_lemma26_uniform
      R hR γ (ε / 2) (by positivity)
    filter_upwards [hl, L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ),
      boundary_error_minus_tendsto.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))]
        with X hl hL hX hr
    intro u hu hXu
    have hu1 := (Real.one_le_sqrt.mpr hX).trans hu
    have hu0 : 0 < u := by linarith
    have h := real_distance_to_high (LambertDigits.Sieve.Shared.Ctau R γ u) c
      (deepTauContribution R γ X u) (highTauContribution R γ X u)
    rw [← full_tau_contribution_eq_deep_add_high R γ hL, full_tau_contribution_eq_short_sum,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have hf := ctau_sub_full_tau_short_sum R γ (X := X) hu0
    have hfar := far_tau_le R γ hu1 hXu
    have hEnd := div_le_div_of_nonneg_left (sq_nonneg (H X : ℝ))
      (show 0 < Real.sqrt X by linarith [Real.one_le_sqrt.mpr hX]) hu
    have hLow := hl u hu hXu
    change boundaryErrorMinus X ≤ ε / 2 at hr
    simp only [boundaryErrorMinus] at hr
    change ‖deepTauContribution R γ X u - (c : ℂ)‖ ≤ ε / 2 at hLow
    linarith
  · exact fun _ hε => tau_high_frequency_signed hH R γ hε

#check @minus_source_intervals
#check @tau_source_intervals
#print axioms minus_source_intervals
#print axioms tau_source_intervals
end LambertDigits.Correlation.Scale

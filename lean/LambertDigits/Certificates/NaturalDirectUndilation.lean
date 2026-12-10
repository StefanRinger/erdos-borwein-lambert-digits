import LambertDigits.Certificates.NaturalDirectJensen

/-!
# De-dilation at unchanged original scales

The only finite-field input is the convergence of the restored actual
physical-window error. The deterministic selected-start estimate supplies
its fixed factor r, while the established positional error tends to zero.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectNatural
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Digits.Laws
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

theorem phase_dilatations_error_tendsto (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (R : ℕ) (hR : 0 < R)
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (hsource : Tendsto (fun Y => PureDirectWindows.sourceError d sites k₀ Y (r*R)
      (windowTheta d sites k₀ θ)) atTop (𝓝 0)) (ψ : Fin (phasePeriod r t)) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (phaseTest d sites k₀ θ ψ.val)
      (D Y) Y (rectangleLimit d sites k₀ θ ψ.val/(phasePeriod r t : ℂ))) atTop (𝓝 0) := by
  have hlim := (hsource.const_mul (r : ℝ)).add positions_error_full_tendsto
  apply squeeze_zero' (Eventually.of_forall fun Y => LambertDigits.Probability.dilation_error_nonneg _ _ _ _)
    ?_ (by simpa only [mul_zero,add_zero] using hlim)
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_four_Q_le_N,
    minus_window_width_eventually R,
    ProxyMarkTargets.initial_phase_mean_eventually d sites k₀ hq hprime,
    fixedPeriod_dvd_quotient_eventually (phasePeriod r t) hq,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1]
    with Y hY hN hwide hphase hperiod hlam hnu
  have hX : x0 Y < ell Y-R := by omega
  apply (dilation_error_le_sources_start_error (phaseTest d sites k₀ θ ψ.val)
    (phaseTest_norm_le d sites k₀ θ ψ.val) hY
    (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hX _).trans
  apply add_le_add _ le_rfl
  apply phase_sourceStart_error_le d sites k₀ hr hq Y R hR hX hphase _ _ θ ψ
  · intro v hv
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hv)
      ((dilations_le hv).trans (by nlinarith [D_pos Y]))
  · intro v hv
    exact hperiod v (dilations_pos hv) (dilations_le hv)

/-- Original phasewise rectangle law from restored source errors on all scales. -/
theorem rectangle_phase_all_scales (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (R : ℕ) (hR : 0 < R)
    (θ : Fin (r*R) → FiniteProxyLabel d sites k₀ (phasePeriod r t) → ℝ)
    (hsource : Tendsto (fun Y => PureDirectWindows.sourceError d sites k₀ Y (r*R)
      (windowTheta d sites k₀ θ)) atTop (𝓝 0)) (ψ : Fin (phasePeriod r t)) :
    Tendsto (scaleMean (phaseTest d sites k₀ θ ψ.val)) atTop
      (𝓝 (rectangleLimit d sites k₀ θ ψ.val/(phasePeriod r t : ℂ))) := by
  have hh := undilation_on (phaseTest d sites k₀ θ ψ.val)
    (phaseTest_norm_le d sites k₀ θ ψ.val) Set.univ _
    (by simpa using phase_dilatations_error_tendsto d sites k₀ hr hq hprime R hR θ hsource ψ)
  simpa using hh

end LambertDigits.Certificates.PureDirectNatural

#print axioms LambertDigits.Certificates.PureDirectNatural.rectangle_phase_all_scales

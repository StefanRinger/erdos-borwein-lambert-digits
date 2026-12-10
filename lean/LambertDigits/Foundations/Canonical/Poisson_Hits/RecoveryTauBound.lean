import LambertDigits.Foundations.Canonical.Poisson_Hits.RecoveryTau

/-! # The full absolute conditional τ hit-count law -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem tau_outside_window_mean_tendsto (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    Tendsto (fun Y => tauOutsideWindowMean Y (1 / 2) R hR (theta Y)) l (𝓝 0) := by
  apply squeeze_zero' _ _
    (show Tendsto (fun Y => 4 * (R : ℝ) * tauOutsideMean Y (1 / 2)) l (𝓝 0) from
      by simpa only [mul_zero] using
        (tau_outside_mean_full_tendsto.mono_left hl).const_mul (4 * (R : ℝ)))
  · exact Eventually.of_forall fun Y => tau_outside_window_mean_nonneg Y (1 / 2) R hR (theta Y)
  · filter_upwards [(lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 1).filter_mono hl,
      minus_cell_incidence_pos.filter_mono hl,
      (minus_window_width_eventually R).filter_mono hl] with Y hlam hnu hJ hb
    apply tau_outside_window_mean_le Y (1 / 2) R hR hJ.1 hb (theta Y)
    intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans (by nlinarith [D_pos Y]))

/-- The full marked arithmetic fibres have the literal product-Poisson
target, before any averaging in dilation is removed. -/
theorem tau_sources_poisson_error_for_r_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0))
    (theta : ℝ → Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => tauSourcesPoissonError Y R hR (theta Y)) l (𝓝 0) := by
  have hi := tau_inner_poisson_error_tendsto h26 hBudget hProjektion R hR hl hex theta
  have ha := tau_outside_window_mean_tendsto R hR hl (fun Y => tauWindowTheta R (theta Y))
  exact squeeze_zero' (Eventually.of_forall fun Y => tau_sources_poisson_error_nonneg Y R hR (theta Y))
    (Eventually.of_forall fun Y => tau_sources_poisson_error_le Y R hR (theta Y))
    (by simpa only [add_zero] using hi.add ha)

/-- Family form on one unchanged scale filter, matching the joint excess
assumption at every fixed mark resolution. -/
theorem tau_sources_poisson_error_tendsto
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) l (𝓝 0))
    (R : ℕ) (hR : 1 ≤ R) (theta : ℝ → Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => tauSourcesPoissonError Y R hR (theta Y)) l (𝓝 0) :=
  tau_sources_poisson_error_for_r_tendsto h26 hBudget hProjektion R hR hl (hex R hR) theta

#print axioms tau_outside_window_mean_tendsto
#print axioms tau_sources_poisson_error_for_r_tendsto
#print axioms tau_sources_poisson_error_tendsto

end LambertDigits.Poisson.Hits

import LambertDigits.Foundations.Canonical.Collision.FourierTau

/-! high- and low-frequency parts of the actual marked pair sum. -/
noncomputable section
open Finset MeasureTheory LambertDigits.Digits.Laws
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem high_tau_contribution_eq_phases_mean (R : ℕ) (γ : OddResidue R) (X u : ℝ) :
    highTauContribution R γ X u = ∑ b ∈ Icc 1 (H X),
      ∫ θ, (highWeight X θ : ℂ) * tauPhasesMean R γ θ b u ∂frequencyMass := by
  unfold highTauContribution highContribution
  apply sum_congr rfl
  intro b hb
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [tau_phases_mean_eq_correlation]
  unfold highFactor
  ring

theorem deep_tau_contribution_eq_phases_mean (R : ℕ) (γ : OddResidue R)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    deepTauContribution R γ X u = ∑ b ∈ Icc 1 (H X),
      ∫ θ, (eta (L₀ X * θ) : ℂ) * tauPhasesMean R γ θ b u ∂frequencyMass := by
  unfold deepTauContribution
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  unfold tauPhasesMean
  have hpoint (θ : ℝ) : (eta (L₀ X * θ) : ℂ) *
      ((1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        (truePairMarkIndicator R γ b n : ℂ) * ePhase (θ * (tauDefect n b : ℝ))) =
      (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        (truePairMarkIndicator R γ b n : ℂ) *
          ((eta (L₀ X * θ) : ℂ) * ePhase (θ * (tauDefect n b : ℝ))) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro n hn
    rw [integral_const_mul]
    congr 1
    simpa only [frequencyMass, neg_div] using kernel_eq_setIntegral hL (tauDefect n b : ℝ)
  · intro n hn
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_ePhase.comp (continuous_id.mul continuous_const)))).continuousOn.integrableOn_Icc

theorem full_tau_contribution_eq_deep_add_high (R : ℕ) (γ : OddResidue R)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    fullTauContribution R γ X u = deepTauContribution R γ X u + highTauContribution R γ X u := by
  rw [deep_tau_contribution_eq_phases_mean R γ hL, high_tau_contribution_eq_phases_mean,
    ← sum_add_distrib]
  unfold fullTauContribution
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun θ => (eta (L₀ X * θ) : ℂ) * tauPhasesMean R γ θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (tau_phases_mean_continuous R γ b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun θ => (highWeight X θ : ℂ) * tauPhasesMean R γ θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (tau_phases_mean_continuous R γ b u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem absolute_tau_le_frequency_error (R : ℕ) (γ : OddResidue R) (c : ℝ)
    {X u : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 < u) :
    |LambertDigits.Sieve.Shared.Ctau R γ u - c| ≤ farTau R γ X u + (H X : ℝ) ^ 2 / u +
      ‖deepTauContribution R γ X u - (c : ℂ)‖ + ‖highTauContribution R γ X u‖ := by
  have hfull := full_tau_contribution_eq_deep_add_high R γ hL u
  have hnorm : ‖(LambertDigits.Sieve.Shared.Ctau R γ u : ℂ) - fullTauContribution R γ X u‖ =
      |LambertDigits.Sieve.Shared.Ctau R γ u - fullTauShortSum R γ X u| := by
    rw [full_tau_contribution_eq_short_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdecomp : (LambertDigits.Sieve.Shared.Ctau R γ u : ℂ) - (c : ℂ) =
      ((LambertDigits.Sieve.Shared.Ctau R γ u : ℂ) - fullTauContribution R γ X u) +
        (deepTauContribution R γ X u - (c : ℂ)) + highTauContribution R γ X u := by
    rw [hfull]
    ring
  have htri := norm_add_le ((LambertDigits.Sieve.Shared.Ctau R γ u : ℂ) - fullTauContribution R γ X u)
    (deepTauContribution R γ X u - (c : ℂ))
  have htri' := norm_add_le
    (((LambertDigits.Sieve.Shared.Ctau R γ u : ℂ) - fullTauContribution R γ X u) +
      (deepTauContribution R γ X u - (c : ℂ))) (highTauContribution R γ X u)
  rw [← hdecomp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri'
  rw [hnorm] at htri
  have herr := ctau_sub_full_tau_short_sum R γ (X := X) hu
  linarith

#print axioms absolute_tau_le_frequency_error

end LambertDigits.Collision

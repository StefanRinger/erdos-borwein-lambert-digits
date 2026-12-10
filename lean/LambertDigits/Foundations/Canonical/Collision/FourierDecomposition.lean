import LambertDigits.Collision.FourierPairs
import LambertDigits.Collision.PairDistances
import LambertDigits.Collision.LowFrequencyDefinition
import LambertDigits.Foundations.Canonical.Collision.HighFrequencyImport

/-!
# Exact relation between the collision count and high and low frequencies

No analytic approximation is hidden in the identities:
only the already established distant-pair and source-boundary costs lie
outside the Fourier decomposition.
-/

noncomputable section
open Finset MeasureTheory LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem omega_defect_eq_zero_iff (n b : ℕ) :
    omegaDefect n b = 0 ↔ hMinus n = hMinus (n + b) := by
  simpa only [omegaDefect, Nat.cast_add, add_sub_cancel_left] using
    (minus_collision_iff_defect_zero n (n + b)).symm

theorem omega_phases_mean_eq_correlation (θ : ℝ) (b : ℕ) (u : ℝ) :
    omegaPhasesMean θ b u = ePhase (-θ * (b : ℝ)) * omegaCorrelation θ (b : ℤ) u := by
  unfold omegaPhasesMean omegaCorrelation
  rw [normalized_correlation_w1, mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
  have hnb0 : 0 < n + b := by omega
  rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
    integer_valued_extension_nat hnb0]
  simp only [omegaTest, ← ePhase_add]
  congr 1
  simp only [omegaDefect, Int.cast_sub, Int.cast_natCast]
  ring

theorem full_pair_sources_fourier (b : ℕ) (u : ℝ) :
    (∫ θ, omegaPhasesMean θ b u ∂frequencyMass) =
      ((fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) / (u : ℂ) := by
  have hf := finite_count_fourier (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (fun n => omegaDefect n b)
  have hset : (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n => omegaDefect n b = 0) =
      fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b := by
    ext n
    simp only [mem_filter, fullPairSources, omega_defect_eq_zero_iff]
  rw [hset] at hf
  unfold omegaPhasesMean
  rw [integral_const_mul]
  have hint : (∫ θ, ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
      ePhase (θ * (omegaDefect n b : ℝ)) ∂frequencyMass) =
      ((fullPairSources hMinus ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) := by
    rw [frequencyMass, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    exact hf.symm
  rw [hint]
  ring

theorem full_omega_contribution_eq_short_sum (X u : ℝ) :
    fullOmegaContribution X u = (fullMinusShortSum X u : ℂ) := by
  unfold fullOmegaContribution fullMinusShortSum
  simp only [full_pair_sources_fourier, ← sum_div, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

theorem high_omega_contribution_eq_phases_mean (X u : ℝ) :
    highOmegaContribution X u = ∑ b ∈ Icc 1 (H X),
      ∫ θ, (highWeight X θ : ℂ) * omegaPhasesMean θ b u ∂frequencyMass := by
  unfold highOmegaContribution highContribution
  apply sum_congr rfl
  intro b hb
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [omega_phases_mean_eq_correlation]
  unfold highFactor omegaCorrelation
  ring

theorem deep_omega_contribution_eq_phases_mean {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    deepOmegaContribution X u = ∑ b ∈ Icc 1 (H X),
      ∫ θ, (eta (L₀ X * θ) : ℂ) * omegaPhasesMean θ b u ∂frequencyMass := by
  unfold deepOmegaContribution
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  unfold omegaPhasesMean
  have hpoint (θ : ℝ) : (eta (L₀ X * θ) : ℂ) *
      ((1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        ePhase (θ * (omegaDefect n b : ℝ))) =
      (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        (eta (L₀ X * θ) : ℂ) * ePhase (θ * (omegaDefect n b : ℝ)) := by
    rw [← mul_sum]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro n hn
    simpa only [frequencyMass, neg_div] using
      kernel_eq_setIntegral hL (omegaDefect n b : ℝ)
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc

/-- The high- and low-frequency parts give exactly the full positive-distance
sum. The truncation depends only on the outer X. -/
theorem full_omega_contribution_eq_deep_add_high {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    fullOmegaContribution X u = deepOmegaContribution X u + highOmegaContribution X u := by
  rw [deep_omega_contribution_eq_phases_mean hL, high_omega_contribution_eq_phases_mean,
    ← sum_add_distrib]
  unfold fullOmegaContribution
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun θ => (eta (L₀ X * θ) : ℂ) * omegaPhasesMean θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (omega_phases_mean_continuous b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun θ => (highWeight X θ : ℂ) * omegaPhasesMean θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (omega_phases_mean_continuous b u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The absolute deviation of the actual unordered pair count is bounded
by the two error terms and the two frequency contributions. -/
theorem absolute_minus_le_frequency_error {X u : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 < u) :
    |Cminus u - 1 / 2| ≤ farMinus X u + (H X : ℝ) ^ 2 / u +
      ‖deepOmegaContribution X u - (1 / 2 : ℂ)‖ + ‖highOmegaContribution X u‖ := by
  have hfull := full_omega_contribution_eq_deep_add_high hL u
  have hnorm : ‖(Cminus u : ℂ) - fullOmegaContribution X u‖ =
      |Cminus u - fullMinusShortSum X u| := by
    rw [full_omega_contribution_eq_short_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hdecomp : (Cminus u : ℂ) - (1 / 2 : ℂ) =
      ((Cminus u : ℂ) - fullOmegaContribution X u) +
        (deepOmegaContribution X u - (1 / 2 : ℂ)) + highOmegaContribution X u := by
    rw [hfull]
    ring
  have htri := (norm_add_le ((Cminus u : ℂ) - fullOmegaContribution X u)
    (deepOmegaContribution X u - (1 / 2 : ℂ)))
  have htri' := norm_add_le
    (((Cminus u : ℂ) - fullOmegaContribution X u) + (deepOmegaContribution X u - (1 / 2 : ℂ)))
    (highOmegaContribution X u)
  rw [← hdecomp] at htri'
  have ht : ‖(Cminus u : ℂ) - (1 / 2 : ℂ)‖ = |Cminus u - 1 / 2| := by
    have hc : ((Cminus u - 1 / 2 : ℝ) : ℂ) = (Cminus u : ℂ) - (1 / 2 : ℂ) := by
      push_cast
      rfl
    rw [← hc, Complex.norm_real, Real.norm_eq_abs]
  rw [ht] at htri'
  rw [hnorm] at htri
  have herr := cminus_sub_full_minus_short_sum (X := X) hu
  linarith

end LambertDigits.Collision

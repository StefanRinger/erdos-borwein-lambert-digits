import LambertDigits.Collision.FourierPairs
import LambertDigits.Foundations.Canonical.Collision.TauPairDistances
import LambertDigits.Collision.LowFrequencyTauDefinition
import LambertDigits.Foundations.Canonical.Collision.MarkedImport

/-! Actual marked Fourier representation. -/

noncomputable section
open Finset MeasureTheory LambertDigits.Digits.Laws
open scoped BigOperators Classical

namespace LambertDigits.Collision

theorem tau_defect_eq_zero_iff (n b : ℕ) (hn : n ≠ 0) :
    tauDefect n b = 0 ↔ hTau n = hTau (n + b) := by
  have hn' := vTau_le_source hn
  have hnb' := vTau_le_source (by omega : n + b ≠ 0)
  unfold tauDefect hTau
  omega

theorem tau_phases_mean_eq_correlation (R : ℕ) (γ : OddResidue R)
    (θ : ℝ) (b : ℕ) (u : ℝ) :
    tauPhasesMean R γ θ b u = ePhase (-θ * (b : ℝ)) *
      normalizedCorrelation (tauMarkTest R γ (-θ)) (tauMarkTest R γ θ) 1 0 0 (b : ℤ) u := by
  unfold tauPhasesMean
  rw [normalized_correlation_w1, mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
  have hnb0 : 0 < n + b := by omega
  rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
    integer_valued_extension_nat hnb0, ← markClassIndicator_mul]
  have he : ePhase (θ * (tauDefect n b : ℝ)) =
      ePhase (-θ * (b : ℝ)) * ePhase ((-θ) * (vTau n : ℝ)) *
        ePhase (θ * (vTau (n + b) : ℝ)) := by
    rw [← ePhase_add, ← ePhase_add]
    congr 1
    simp only [tauDefect, Int.cast_sub, Int.cast_natCast]
    ring
  rw [he]
  simp only [tauMarkTest]
  ring

theorem full_tau_pair_sources_fourier (R : ℕ) (γ : OddResidue R) (b : ℕ) (u : ℝ) :
    (∫ θ, tauPhasesMean R γ θ b u ∂frequencyMass) =
      ((fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) / (u : ℂ) := by
  let S := (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n =>
    markU n % 2 ^ R = γ.val.val ∧ markU (n + b) % 2 ^ R = γ.val.val)
  have hf := finite_count_fourier S (fun n => tauDefect n b)
  have hset : S.filter (fun n => tauDefect n b = 0) =
      fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b := by
    ext n
    by_cases hn : n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊
    · have hn0 : n ≠ 0 := by have hh := (mem_Ioc.mp hn).1; omega
      simp [S, fullTauPairSources, hn, tau_defect_eq_zero_iff n b hn0,
        and_assoc, and_left_comm, and_comm]
    · simp [S, fullTauPairSources, hn]
  rw [hset] at hf
  have hp (θ : ℝ) : (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
      (truePairMarkIndicator R γ b n : ℂ) * ePhase (θ * (tauDefect n b : ℝ))) =
      ∑ n ∈ S, ePhase (θ * (tauDefect n b : ℝ)) := by
    simp only [S, sum_filter, truePairMarkIndicator]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  unfold tauPhasesMean
  simp_rw [hp]
  rw [integral_const_mul]
  have hint : (∫ θ, ∑ n ∈ S, ePhase (θ * (tauDefect n b : ℝ)) ∂frequencyMass) =
      ((fullTauPairSources R γ ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) := by
    rw [frequencyMass, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    exact hf.symm
  rw [hint]
  ring

theorem full_tau_contribution_eq_short_sum (R : ℕ) (γ : OddResidue R) (X u : ℝ) :
    fullTauContribution R γ X u = (fullTauShortSum R γ X u : ℂ) := by
  unfold fullTauContribution fullTauShortSum
  simp only [full_tau_pair_sources_fourier, ← sum_div, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

#print axioms full_tau_pair_sources_fourier

end LambertDigits.Collision

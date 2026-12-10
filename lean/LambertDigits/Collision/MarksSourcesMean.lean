import LambertDigits.Collision.MarksModelConnection
import LambertDigits.Collision.MarksGlobalRates
import LambertDigits.Collision.LowFrequencyModel
import LambertDigits.Collision.LowFrequencyTauDefinition

/-!
# Actual marked sources and global replacement of the remainder

On one global
event, the actual marks agree with their periodic approximations and
the exponent remainder is at most w. The remainder envelope is bounded
without a mark weight; its summation therefore needs only the already
established unmarked two-shift test.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

theorem tau_global_bad_indicator_sum (X u : ℝ) :
    (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, if tauGlobalGood X u n then (0 : ℝ) else 1) =
      ((tauGlobalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) := by
  rw [tauGlobalBad, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hg : tauGlobalGood X u n <;> simp only [hg, not_true_eq_false,
    not_false_eq_true, if_true, if_false]

theorem tau_sources_mean_bad_comparison {X u M : ℝ} (hu : 0 < u)
    (F G : ℕ → ℂ) (B : ℕ → ℝ)
    (hF : ∀ n, ‖F n‖ ≤ M) (hG : ∀ n, ‖G n‖ ≤ M)
    (hB : ∀ n, 0 ≤ B n)
    (hgood : ∀ n ∈ LambertDigits.Arithmetic.Model.sample u, tauGlobalGood X u n → ‖F n - G n‖ ≤ B n) :
    ‖sourcesMean u F - sourcesMean u G‖ ≤
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u + 2 * M * tauGlobalException X u := by
  calc
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, ‖F n - G n‖) / u :=
      sources_mean_difference_norm_le hu F G
    _ ≤ (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
        (B n + 2 * M * (if tauGlobalGood X u n then (0 : ℝ) else 1))) / u := by
      apply div_le_div_of_nonneg_right _ hu.le
      apply Finset.sum_le_sum
      intro n hn
      by_cases hg : tauGlobalGood X u n
      · simpa only [if_pos hg, mul_zero, add_zero] using hgood n hn hg
      · rw [if_neg hg, mul_one]
        have hh := (norm_sub_le (F n) (G n)).trans (add_le_add (hF n) (hG n))
        linarith [hB n]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, tau_global_bad_indicator_sum]
      change ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) +
        2 * M * ((tauGlobalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ)) / u =
          (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, B n) / u +
            2 * M * (((tauGlobalBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u)
      ring

theorem pair_mark_indicator_eq_periodic_of_tau_global_good {X u : ℝ} {n b : ℕ}
    (hn : n ≠ 0) (hg : tauGlobalGood X u n) (hb : b ≤ H X)
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    truePairMarkIndicator R γ b n = periodicPairMarkIndicator (P X) R γ b n := by
  have hg0 := hg 0 (mem_range.mpr (by omega))
  have hgb := hg b (mem_range.mpr (by omega))
  simp only [Nat.add_zero] at hg0
  unfold truePairMarkIndicator periodicPairMarkIndicator
  rw [markU_eq_periodicMark_at_P hn hg0.1,
    markU_eq_periodicMark_at_P (by omega : n + b ≠ 0) hgb.1]

theorem tau_defect_on_tau_global_good {X u : ℝ} {n b : ℕ}
    (hn : 0 < n) (hg : tauGlobalGood X u n) (hb : b ≤ H X) :
    (tauDefect n b : ℝ) = meanDefect X u n b + tauRestDelta X u n b := by
  simpa only [tauDefect, Int.cast_sub, Int.cast_natCast, meanDefect] using
    v_tau_difference_on_tau_global_good hn hg hb

theorem deep_tau_contribution_eq_sum_sources_mean (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) :
    deepTauContribution R γ X u = ∑ b ∈ Icc 1 (H X),
      sourcesMean u (fun n => (truePairMarkIndicator R γ b n : ℂ) *
        kernel (L₀ X) (tauDefect n b : ℝ)) := by
  unfold deepTauContribution sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← Finset.sum_div]
  ring

def markedMiddleKernelContribution (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), sourcesMean u (fun n =>
    (periodicPairMarkIndicator (P X) R γ b n : ℂ) * kernel (L₀ X) (meanDefect X u n b))

def periodicMarkedPoissonSum (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X),
    poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
      (fun j => kernel (L₀ X) ((j : ℝ) - b)) *
        (periodicPairMarkAverage (P X) R γ b u : ℂ)

theorem tau_kernel_sources_remainder_replacement {X u M A : ℝ} {b : ℕ}
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (hu : 0 < u) (hb : b ≤ H X) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖sourcesMean u (fun n => (truePairMarkIndicator R γ b n : ℂ) *
        kernel (L₀ X) (tauDefect n b : ℝ)) -
      sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
        kernel (L₀ X) (meanDefect X u n b))‖ ≤
        A * (profileSourcesMean X u (L₀ X) b).re + 2 * M * tauGlobalException X u := by
  have hnorm {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ 1) : ‖z * kernel (L₀ X) x‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
      (by simpa only [one_mul] using hK x)
  have hh := tau_sources_mean_bad_comparison (X := X) hu
    (fun n => (truePairMarkIndicator R γ b n : ℂ) * kernel (L₀ X) (tauDefect n b : ℝ))
    (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
      kernel (L₀ X) (meanDefect X u n b))
    (fun n => A * gridProfile (L₀ X) (meanDefect X u n b))
    (fun n => hnorm (truePairMarkIndicator_norm_le_one R γ b n))
    (fun n => hnorm (periodicPairMarkIndicator_norm_le_one (P X) R γ b n))
    (fun n => mul_nonneg hA (gridProfile_nonneg _ _)) (by
      intro n hn hg
      have hnpos : 0 < n := by
        have hh := (Finset.mem_Ioc.mp hn).1
        omega
      rw [pair_mark_indicator_eq_periodic_of_tau_global_good hnpos.ne' hg hb,
        tau_defect_on_tau_global_good hnpos hg hb, ← mul_sub, norm_mul]
      calc
        _ ≤ 1 * ‖kernel (L₀ X) (meanDefect X u n b + tauRestDelta X u n b) -
            kernel (L₀ X) (meanDefect X u n b)‖ :=
          mul_le_mul_of_nonneg_right (periodicPairMarkIndicator_norm_le_one (P X) R γ b n)
            (norm_nonneg _)
        _ ≤ _ := by
          simpa only [one_mul] using hshift _ _ (tauRestDelta_abs_le X u n b))
  have he : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      A * gridProfile (L₀ X) (meanDefect X u n b)) / u =
        A * (profileSourcesMean X u (L₀ X) b).re := by
    rw [profileSourcesMean, sources_mean_of_real_re, ← Finset.mul_sum]
    ring
  rwa [he] at hh

theorem deep_tau_contribution_mean_le {X u M A : ℝ}
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (hu : 0 < u) (hA : 0 ≤ A)
    (hK : ∀ x : ℝ, ‖kernel (L₀ X) x‖ ≤ M)
    (hshift : ∀ x δ : ℝ, |δ| ≤ (w X : ℝ) →
      ‖kernel (L₀ X) (x + δ) - kernel (L₀ X) x‖ ≤ A * gridProfile (L₀ X) x) :
    ‖deepTauContribution R γ X u - markedMiddleKernelContribution R γ X u‖ ≤
      A * meanProfileSum X u (L₀ X) + 2 * M * (H X : ℝ) * tauGlobalException X u := by
  rw [deep_tau_contribution_eq_sum_sources_mean, markedMiddleKernelContribution,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ‖sourcesMean u (fun n => (truePairMarkIndicator R γ b n : ℂ) *
          kernel (L₀ X) (tauDefect n b : ℝ)) -
          sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
            kernel (L₀ X) (meanDefect X u n b))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Icc 1 (H X),
        (A * (profileSourcesMean X u (L₀ X) b).re + 2 * M * tauGlobalException X u) := by
      apply Finset.sum_le_sum
      intro b hb
      exact tau_kernel_sources_remainder_replacement R γ hu (Finset.mem_Icc.mp hb).2 hA hK hshift
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        meanProfileSum]
      ring

theorem marked_middle_kernel_contribution_model_le {X u ε : ℝ}
    (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (hTest : ∀ b ∈ Icc 1 (H X),
      ‖sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
          kernel (L₀ X) (meanDefect X u n b)) -
        (periodicPairMarkAverage (P X) R γ b u : ℂ) *
          poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
            (fun j => kernel (L₀ X) ((j : ℝ) - b))‖ ≤ ε) :
    ‖markedMiddleKernelContribution R γ X u - periodicMarkedPoissonSum R γ X u‖ ≤
      (H X : ℝ) * ε := by
  unfold markedMiddleKernelContribution periodicMarkedPoissonSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ Icc 1 (H X),
        ‖sourcesMean u (fun n => (periodicPairMarkIndicator (P X) R γ b n : ℂ) *
          kernel (L₀ X) (meanDefect X u n b)) -
          poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
            (fun j => kernel (L₀ X) ((j : ℝ) - b)) *
              (periodicPairMarkAverage (P X) R γ b u : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Icc 1 (H X), ε := by
      apply Finset.sum_le_sum
      intro b hb
      simpa only [mul_comm] using hTest b hb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

#print axioms tau_kernel_sources_remainder_replacement
#print axioms deep_tau_contribution_mean_le
#print axioms marked_middle_kernel_contribution_model_le

end LambertDigits.Collision

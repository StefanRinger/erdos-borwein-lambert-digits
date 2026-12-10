import LambertDigits.Normality.Divergence.Pisot.RemainderSource
import LambertDigits.Normality.Divergence.Pisot.ModelBounds
import LambertDigits.Normality.Divergence.Exponential.RemainderLimit
import LambertDigits.Normality.Divergence.Exponential.MembershipBound

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.APMoments
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Pisot

/-- Paper: thm:J (Theorem 7.1), vanishing normalized entropy of the literal signed V/Q/Ecap record. -/
def multiplicativeRemainderBudget {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) : ℝ :=
  ((multiplicativeShifts d Y).card : ℝ) * Exponential.RemainderLimit.restEntropyTerms d Y / log 2

/-- Paper: thm:J (Theorem 7.1), vanishing normalized entropy of the literal signed V/Q/Ecap record. -/
theorem multiplicative_remainder_budget_normalized_tendsto {a : ℕ} (d : MStarDataDiv a)
     :
    Tendsto (fun Y => multiplicativeRemainderBudget d Y /
      (((dilations (multiplicativeD d Y)).card : ℝ) * multiplicativeEll d Y)) atTop (𝓝 0) := by
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hmajor := ((Exponential.RemainderLimit.restEntropyTerms_tendsto_zero d).const_mul 10).div_const (log 2)
  simp only [mul_zero, zero_div] at hmajor
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall fun Y => div_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Exponential.RemainderLimit.restEntropyTerms_nonneg d Y)) hlog.le)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_window_card_le_word_mass d,
      (Exponential.ActiveParameters.ell_tendsto d).eventually_gt_atTop 0] with Y hcard hell
    have hM : (0 : ℝ) < (dilations (multiplicativeD d Y)).card :=
      Nat.cast_pos.mpr (dilations_card_pos (d.dilationNat_pos Y))
    have hL : (0 : ℝ) < multiplicativeEll d Y := Nat.cast_pos.mpr hell
    apply (div_le_iff₀ (mul_pos hM hL)).mpr
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (Exponential.RemainderLimit.restEntropyTerms_nonneg d Y)) hlog.le
    unfold multiplicativeRemainderBudget
    convert hh using 1 <;> ring

/-- Paper: thm:J (Theorem 7.1), vanishing normalized entropy of the literal signed V/Q/Ecap record. -/
def multiplicativeMeanRemainderEntropy {a : ℕ} (d : MStarDataDiv a)
    (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD d Y)),
    discreteEntropyBit (multiplicativeMassNat d Y s) (multiplicativeWNat d Y s)) /
      (frameworkModulus (multiplicativeD d Y) : ℝ)

/-- Paper: thm:J (Theorem 7.1), vanishing normalized entropy of the literal signed V/Q/Ecap record. -/
theorem eventually_multiplicative_mean_remainder_entropy_bounds {a : ℕ} (d : MStarDataDiv a)
     :
    ∀ᶠ Y : ℕ in atTop, 0 ≤ multiplicativeMeanRemainderEntropy d Y ∧
      multiplicativeMeanRemainderEntropy d Y ≤ multiplicativeRemainderBudget d Y := by
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD d Y := by
    filter_upwards [(Exponential.ActiveParameters.D_tendsto d).eventually_ge_atTop (d.S₀.sup id)] with Y hY
    exact fun p hp => (le_sup hp).trans hY
  filter_upwards [eventually_multiplicative_model d,
    Exponential.ActiveParameters.AP_size_eventually d,
    eventually_signed_arithmetic_bounds d, hS]
      with Y hK hsize hbounds hSY
  have hQ : 0 < frameworkModulus (multiplicativeD d Y) := framework_modulus_pos _
  have hN : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y := by
    simpa only [modulus_eq_active] using hsize
  let H (s : ℕ) := (apSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s hQ hN).H
    (signedPaperRemainderField d (multiplicativeD d Y) (multiplicativePrimes d Y)
      (frameworkModulus (multiplicativeD d Y)) (multiplicativeShifts d Y) s)
  have heq : multiplicativeMeanRemainderEntropy d Y =
      ((∑ s ∈ range (frameworkModulus (multiplicativeD d Y)), H s) /
        (frameworkModulus (multiplicativeD d Y) : ℝ)) / log 2 := by
    unfold multiplicativeMeanRemainderEntropy
    simp_rw [multiplicative_w_nat_entropy_eq d Y _ (hK _) hN]
    change ((∑ s : Fin (frameworkModulus (multiplicativeD d Y)), H s.val / log 2) /
      (frameworkModulus (multiplicativeD d Y) : ℝ)) = _
    rw [← sum_div, Fin.sum_univ_eq_sum_range H]
    ring
  have hmod : ∀ p ∈ (frameworkModulus (multiplicativeD d Y)).factorization.support,
      p ≤ multiplicativeD d Y := by
    simpa only [modulus_eq_active] using Exponential.ActiveParameters.Q_prime_support d Y
  have hread : ∀ r ∈ Ioc (multiplicativeD d Y / 2) (multiplicativeD d Y),
      r ∣ frameworkModulus (multiplicativeD d Y) := by
    intro r hr
    rw [modulus_eq_active]
    exact Exponential.ActiveParameters.dilation_dvd_Q d Y hr
  have hcut : ∀ p ∈ smallPrimeWindow (multiplicativeD d Y),
      multiplicativeD d Y ≤ p ^ (frameworkModulus (multiplicativeD d Y)).factorization p := by
    intro p hp
    rw [modulus_eq_active]
    exact (Exponential.ActiveParameters.Q_prime_power d Y hp).le
  have hfinite := mean_signed_paper_remainder_field_entropy_le d hQ hN
    (d.dilationNat_pos Y) hmod hSY hread hcut (multiplicativeShifts d Y)
      (Exponential.ActiveParameters.w d Y) (Exponential.ActiveParameters.z d Y)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).1)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).2)
  rw [← multiplicative_primes_eq_reference d Y] at hfinite
  have hf : (∑ s ∈ range (frameworkModulus (multiplicativeD d Y)), H s) /
      (frameworkModulus (multiplicativeD d Y) : ℝ) ≤
      ((multiplicativeShifts d Y).card : ℝ) * Exponential.RemainderLimit.restEntropyTerms d Y := by
    simpa only [H, Exponential.RemainderLimit.restEntropyTerms, Exponential.ReadDensity.readDensity,
      modulus_eq_active, multiplicativeN, multiplicativeD, Exponential.ActiveParameters.N,
      Exponential.ActiveParameters.D, Exponential.ActiveParameters.w, Exponential.ActiveParameters.z,
      Exponential.ActiveParameters.lambda] using hfinite
  rw [heq]
  constructor
  · exact div_nonneg (div_nonneg (sum_nonneg (fun s _ => Sample.H_nonneg _ _))
      (Nat.cast_nonneg _)) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact div_le_div_of_nonneg_right hf (log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Paper: thm:J (Theorem 7.1), vanishing normalized entropy of the literal signed V/Q/Ecap record. -/
theorem multiplicative_mean_remainder_entropy_tendsto {a : ℕ} (d : MStarDataDiv a)
     :
    Tendsto (fun Y => multiplicativeMeanRemainderEntropy d Y /
      (((dilations (multiplicativeD d Y)).card : ℝ) * multiplicativeEll d Y)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (multiplicative_remainder_budget_normalized_tendsto d)
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d] with Y hY
    exact div_nonneg hY.1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d] with Y hY
    exact div_le_div_of_nonneg_right hY.2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms multiplicative_mean_remainder_entropy_tendsto

end LambertDigits.Normality.Divergence.Pisot

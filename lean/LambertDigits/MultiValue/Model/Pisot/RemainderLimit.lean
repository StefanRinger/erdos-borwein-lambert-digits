import LambertDigits.MultiValue.Model.Pisot.RemainderSource
import LambertDigits.MultiValue.Model.Pisot.ModelBounds
import LambertDigits.MultiValue.Model.Exponential.RemainderLimit
import LambertDigits.Normality.Divergence.Exponential.MembershipBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.MultiValue.Model.Exponential LambertDigits.MultiValue.Model.Exponential.APMoments
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot

/-- Vanishing normalized entropy of the literal signed V/Q/Ecap record.
-/
def multiplicativeRemainderBudget {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) : ℝ :=
  ((multiplicativeShifts d Y).card : ℝ) * Exponential.RemainderLimit.restEntropyTerms d Y / log 2

/-- Vanishing normalized entropy of the literal signed V/Q/Ecap record.
-/
theorem multiplicative_remainder_budget_normalized_tendsto {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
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
  · filter_upwards [LambertDigits.Normality.Divergence.Pisot.eventually_window_card_le_word_mass d.majorantModel,
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.ell_tendsto d.majorantModel).eventually_gt_atTop 0] with Y hcard hell
    have hM : (0 : ℝ) < (dilations (multiplicativeD d Y)).card :=
      Nat.cast_pos.mpr (dilations_card_pos (d.dilationNat_pos Y))
    have hL : (0 : ℝ) < multiplicativeEll d Y := Nat.cast_pos.mpr hell
    apply (div_le_iff₀ (mul_pos hM hL)).mpr
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (Exponential.RemainderLimit.restEntropyTerms_nonneg d Y)) hlog.le
    unfold multiplicativeRemainderBudget
    convert hh using 1 <;> ring

/-- Vanishing normalized entropy of the literal signed V/Q/Ecap record.
-/
def multiplicativeMeanRemainderEntropy {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD d Y)),
    discreteEntropyBit (multiplicativeMassNat d Y s) (multiplicativeWNat d Y s)) /
      (frameworkModulus (multiplicativeD d Y) : ℝ)

/-- Vanishing normalized entropy of the literal signed V/Q/Ecap record.
-/
theorem eventually_multiplicative_mean_remainder_entropy_bounds {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
     :
    ∀ᶠ Y : ℕ in atTop, 0 ≤ multiplicativeMeanRemainderEntropy d Y ∧
      multiplicativeMeanRemainderEntropy d Y ≤ multiplicativeRemainderBudget d Y := by
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD d Y := by
    filter_upwards [(LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_tendsto d.majorantModel).eventually_ge_atTop (d.S₀.sup id)] with Y hY
    exact fun p hp => (le_sup hp).trans hY
  filter_upwards [eventually_multiplicative_model d,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel,
    LambertDigits.Normality.Divergence.Pisot.eventually_signed_arithmetic_bounds d.majorantModel, hS]
      with Y hK hsize hbounds hSY
  have hQ : 0 < frameworkModulus (multiplicativeD d Y) := framework_modulus_pos _
  have hN : 2 * frameworkModulus (multiplicativeD d Y) ≤ multiplicativeN d Y := by
    simpa only [LambertDigits.Normality.Divergence.Pisot.modulus_eq_active] using hsize
  let H (s : ℕ) := (apSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s hQ hN).H
    (signedPaperRemainderField d (multiplicativeD d Y) (multiplicativeClassPrimes d Y)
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
    simpa only [LambertDigits.Normality.Divergence.Pisot.modulus_eq_active] using LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_prime_support d.majorantModel Y
  have hread : ∀ r ∈ Ioc (multiplicativeD d Y / 2) (multiplicativeD d Y),
      r ∣ frameworkModulus (multiplicativeD d Y) := by
    intro r hr
    rw [LambertDigits.Normality.Divergence.Pisot.modulus_eq_active]
    exact LambertDigits.Normality.Divergence.Exponential.ActiveParameters.dilation_dvd_Q d.majorantModel Y hr
  have hcut : ∀ p ∈ smallPrimeWindow (multiplicativeD d Y),
      multiplicativeD d Y ≤ p ^ (frameworkModulus (multiplicativeD d Y)).factorization p := by
    intro p hp
    rw [LambertDigits.Normality.Divergence.Pisot.modulus_eq_active]
    exact (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_prime_power d.majorantModel Y hp).le
  have hfinite := mean_signed_paper_remainder_field_entropy_le d hQ hN
    (d.dilationNat_pos Y) hmod hSY hread hcut (multiplicativeShifts d Y)
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.w d.majorantModel Y) (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.z d.majorantModel Y)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).1)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).2)
  simp_rw [← multiplicative_class_primes_eq_reference d Y] at hfinite
  have hf : (∑ s ∈ range (frameworkModulus (multiplicativeD d Y)), H s) /
      (frameworkModulus (multiplicativeD d Y) : ℝ) ≤
      ((multiplicativeShifts d Y).card : ℝ) * Exponential.RemainderLimit.restEntropyTerms d Y := by
    simpa only [H, Exponential.RemainderLimit.restEntropyTerms, Exponential.RemainderLimit.readDensity, LambertDigits.Normality.Divergence.Exponential.ReadDensity.readDensity,
      LambertDigits.Normality.Divergence.Pisot.modulus_eq_active, multiplicativeN, multiplicativeD, LambertDigits.Normality.Divergence.Pisot.multiplicativeN,
      LambertDigits.Normality.Divergence.Pisot.multiplicativeD, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N,
      LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.w,
      LambertDigits.Normality.Divergence.Exponential.ActiveParameters.z, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda,
      MultiValueData.dilationNat, MultiValueData.activeSampleSizeNat, MultiValueData.modulusNat,
      MultiValueData.activeWindowUpper, MultiValueData.activeScale, MultiValueData.activeMass,
      LambertDigits.Normality.Divergence.MStarDataDiv.activeScale,
      show d.majorantModel.P₀ = d.P₀ from rfl] using hfinite
  rw [heq]
  constructor
  · exact div_nonneg (div_nonneg (sum_nonneg (fun s _ => Sample.H_nonneg _ _))
      (Nat.cast_nonneg _)) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact div_le_div_of_nonneg_right hf (log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Vanishing normalized entropy of the literal signed V/Q/Ecap record.
-/
theorem multiplicative_mean_remainder_entropy_tendsto {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
     :
    Tendsto (fun Y => multiplicativeMeanRemainderEntropy d Y /
      (((dilations (multiplicativeD d Y)).card : ℝ) * multiplicativeEll d Y)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (multiplicative_remainder_budget_normalized_tendsto d)
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d] with Y hY
    exact div_nonneg hY.1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d] with Y hY
    exact div_le_div_of_nonneg_right hY.2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms multiplicative_mean_remainder_entropy_tendsto

end LambertDigits.MultiValue.Model.Pisot

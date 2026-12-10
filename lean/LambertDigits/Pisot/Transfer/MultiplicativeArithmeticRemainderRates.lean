import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainderSource
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationWindow
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderClosure

/-! # The signed shared remainder has vanishing normalized entropy -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Resonance.Geometry.Converse.APMoments
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def multiplicativeRemainderBudget {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ) : ℝ :=
  ((multiplicativeShifts eta c Y).card : ℝ) * ExponentialParameters.restEntropyTerms d Y / log 2

theorem eventually_multiplicative_shifts_card_le {eta c : ℝ}
    (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts eta c Y).card : ℝ) ≤
        10 * ((dilations (multiplicativeD Y)).card : ℝ) * multiplicativeEll Y := by
  filter_upwards [eventually_multiplicative_read_length heta hc,
    multiplicative_ell_tendsto.eventually_ge_atTop 1] with Y hlen hell
  have hf := Nat.lt_floor_add_one (multiplicativeLambda Y ^ 2)
  change multiplicativeLambda Y ^ 2 < (multiplicativeEll Y : ℝ) + 1 at hf
  have he : (1 : ℝ) ≤ multiplicativeEll Y := by exact_mod_cast hell
  have hlen4 : ((multiplicativeEll Y + 2 * multiplicativeH eta c Y + 2 : ℕ) : ℝ) ≤
      4 * (multiplicativeEll Y : ℝ) := by linarith
  have hD : 1 ≤ multiplicativeD Y := LambertDigits.Arithmetic.Model.PaperParameter.D_pos _
  have hd : (1 : ℝ) ≤ multiplicativeD Y := by exact_mod_cast hD
  have hm : multiplicativeD Y ≤ 2 * (dilations (multiplicativeD Y)).card := by
    rw [dilations, Nat.card_Ioc]
    omega
  have hmr : (multiplicativeD Y : ℝ) ≤ 2 * ((dilations (multiplicativeD Y)).card : ℝ) := by
    exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_left hlen4 (Nat.cast_nonneg (multiplicativeD Y) : (0 : ℝ) ≤ _)
  have hpm := mul_le_mul_of_nonneg_right hmr (show (0 : ℝ) ≤ multiplicativeEll Y by positivity)
  rw [multiplicative_shifts_card]
  push_cast at hp ⊢
  nlinarith [mul_le_mul hd he (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ multiplicativeD Y)]

theorem multiplicative_remainder_budget_normalized_tendsto {a : ℕ} (d : MStarData a)
    {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => multiplicativeRemainderBudget d eta c Y /
      (((dilations (multiplicativeD Y)).card : ℝ) * multiplicativeEll Y)) atTop (𝓝 0) := by
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hmajor := ((ExponentialParameters.restEntropyTerms_tendsto_zero d).const_mul 10).div_const (log 2)
  simp only [mul_zero, zero_div] at hmajor
  apply squeeze_zero' _ _ hmajor
  · exact Eventually.of_forall fun Y => div_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ExponentialParameters.restEntropyTerms_nonneg d Y)) hlog.le)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_multiplicative_shifts_card_le heta hc,
      multiplicative_ell_tendsto.eventually_gt_atTop 0] with Y hcard hell
    have hM : (0 : ℝ) < (dilations (multiplicativeD Y)).card :=
      Nat.cast_pos.mpr (dilations_card_pos (LambertDigits.Arithmetic.Model.PaperParameter.D_pos _))
    have hL : (0 : ℝ) < multiplicativeEll Y := Nat.cast_pos.mpr hell
    apply (div_le_iff₀ (mul_pos hM hL)).mpr
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (ExponentialParameters.restEntropyTerms_nonneg d Y)) hlog.le
    unfold multiplicativeRemainderBudget
    convert hh using 1 <;> ring

def multiplicativeMeanRemainderEntropy {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) : ℝ :=
  (∑ s : Fin (frameworkModulus (multiplicativeD Y)),
    discreteEntropyBit (multiplicativeMassNat d eta c Y s) (multiplicativeWNat d eta c Y s)) /
      (frameworkModulus (multiplicativeD Y) : ℝ)

theorem eventually_multiplicative_mean_remainder_entropy_bounds {a : ℕ} (d : MStarData a)
    {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, 0 ≤ multiplicativeMeanRemainderEntropy d eta c Y ∧
      multiplicativeMeanRemainderEntropy d eta c Y ≤ multiplicativeRemainderBudget d eta c Y := by
  have hS : ∀ᶠ Y in atTop, ∀ p ∈ d.S₀, p ≤ multiplicativeD Y := by
    filter_upwards [multiplicative_d_tendsto.eventually_ge_atTop (d.S₀.sup id)] with Y hY
    exact fun p hp => (le_sup hp).trans hY
  filter_upwards [eventually_multiplicative_model d heta hc,
    eventually_four_multiplicative_modulus_le,
    eventually_multiplicative_shifts_arithmetic_bounds heta hc, hS]
      with Y hK hsize hbounds hSY
  have hQ : 0 < frameworkModulus (multiplicativeD Y) := framework_modulus_pos _
  have hN : 2 * frameworkModulus (multiplicativeD Y) ≤ multiplicativeN Y := by
    have hh : 2 * (frameworkModulus (multiplicativeD Y) : ℝ) ≤ multiplicativeN Y := by
      linarith [show (0 : ℝ) ≤ (frameworkModulus (multiplicativeD Y) : ℝ) by positivity]
    exact_mod_cast hh
  let H (s : ℕ) := (apSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s hQ hN).H
    (signedPaperRemainderField d (multiplicativeD Y) (multiplicativePrimes d Y)
      (frameworkModulus (multiplicativeD Y)) (multiplicativeShifts eta c Y) s)
  have heq : multiplicativeMeanRemainderEntropy d eta c Y =
      ((∑ s ∈ range (frameworkModulus (multiplicativeD Y)), H s) /
        (frameworkModulus (multiplicativeD Y) : ℝ)) / log 2 := by
    unfold multiplicativeMeanRemainderEntropy
    simp_rw [multiplicative_w_nat_entropy_eq d eta c Y _ (hK _) hN]
    change ((∑ s : Fin (frameworkModulus (multiplicativeD Y)), H s.val / log 2) /
      (frameworkModulus (multiplicativeD Y) : ℝ)) = _
    rw [← sum_div, Fin.sum_univ_eq_sum_range H]
    ring
  have hmod : ∀ p ∈ (frameworkModulus (multiplicativeD Y)).factorization.support,
      p ≤ multiplicativeD Y := by
    intro p hp
    rw [(multiplicative_scales_eq_reference Y).2.2.2] at hp
    simpa only [(multiplicative_scales_eq_reference Y).1] using
      ExponentialParameters.Q_prime_support Y p hp
  have hread : ∀ r ∈ Ioc (multiplicativeD Y / 2) (multiplicativeD Y),
      r ∣ frameworkModulus (multiplicativeD Y) := by
    intro r hr
    rw [(multiplicative_scales_eq_reference Y).2.2.2]
    exact ExponentialParameters.dilation_dvd_Q Y hr
  have hcut : ∀ p ∈ smallPrimeWindow (multiplicativeD Y),
      multiplicativeD Y ≤ p ^ (frameworkModulus (multiplicativeD Y)).factorization p := by
    intro p hp
    rw [(multiplicative_scales_eq_reference Y).2.2.2]
    exact (ExponentialParameters.Q_prime_power Y hp).le
  have hfinite := mean_signed_paper_remainder_field_entropy_le d hQ hN
    (LambertDigits.Arithmetic.Model.PaperParameter.D_pos _) hmod hSY hread hcut (multiplicativeShifts eta c Y)
      (ExponentialParameters.w Y) (ExponentialParameters.z Y)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).1)
        (fun s hs t ht n hn => (hbounds s hs t ht n hn).2)
  rw [← multiplicative_primes_eq_reference d Y] at hfinite
  have hf : (∑ s ∈ range (frameworkModulus (multiplicativeD Y)), H s) /
      (frameworkModulus (multiplicativeD Y) : ℝ) ≤
      ((multiplicativeShifts eta c Y).card : ℝ) * ExponentialParameters.restEntropyTerms d Y := by
    simpa only [H, ExponentialParameters.restEntropyTerms, ExponentialParameters.readDensity,
      (multiplicative_scales_eq_reference Y).2.2.2, multiplicativeN, ExponentialParameters.N,
      multiplicativeD, MultiplicativeReal.multiplicativeD, ExponentialParameters.D] using hfinite
  rw [heq]
  constructor
  · exact div_nonneg (div_nonneg (sum_nonneg (fun s _ => Sample.H_nonneg _ _))
      (Nat.cast_nonneg _)) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact div_le_div_of_nonneg_right hf (log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem multiplicative_mean_remainder_entropy_tendsto {a : ℕ} (d : MStarData a)
    {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    Tendsto (fun Y => multiplicativeMeanRemainderEntropy d eta c Y /
      (((dilations (multiplicativeD Y)).card : ℝ) * multiplicativeEll Y)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (multiplicative_remainder_budget_normalized_tendsto d heta hc)
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d heta hc] with Y hY
    exact div_nonneg hY.1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_multiplicative_mean_remainder_entropy_bounds d heta hc] with Y hY
    exact div_le_div_of_nonneg_right hY.2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

#print axioms multiplicative_mean_remainder_entropy_tendsto

end LambertDigits.Pisot.Transfer

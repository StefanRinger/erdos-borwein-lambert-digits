import LambertDigits.Rates.Pisot.Arithmetic.RemainderBudget
import LambertDigits.Rates.ArithmeticRemainderRate

/-! (Q2), the actual signed remainder at the optimized rate. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical BigOperators Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

/-- The complete actual signed source satisfies the literal Q2 budget with `CV=104`. -/
theorem multiplicative_remainder_bits_budget_eventually (hpadding : 0≤padding) :
    ∀ᶠ Y in atTop,
    0≤multiplicativeMeanRemainderEntropy d padding Y ∧
    multiplicativeMeanRemainderEntropy d padding Y /
      (((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y)≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (LambertDigits.Rates.Arithmetic.D d Y)*
          (log (5*LambertDigits.Rates.Arithmetic.nu d Y+104)/log 2+4)+
        20*((smallPrimeWindow (LambertDigits.Rates.Arithmetic.D d Y)).card:ℝ)/(LambertDigits.Rates.Arithmetic.D d Y:ℝ) := by
  have hDlim : Tendsto (fun Y => (LambertDigits.Rates.Arithmetic.D d Y:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (LambertDigits.Rates.Arithmetic.D_tendsto d)
  filter_upwards [eventually_multiplicative_model d padding hpadding,
    (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_ge_atTop 4096,
    (LambertDigits.Rates.Arithmetic.D_tendsto d).eventually_ge_atTop 72,
    hDlim.eventually_ge_atTop (4*log (8*d.majorantBase^2:ℕ)),
    (LambertDigits.Rates.Arithmetic.D_boundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1),
    LambertDigits.Rates.Arithmetic.two_Q_le_N_eventually d,
    LambertDigits.Rates.Arithmetic.exceptional_primes_small_eventually d,
    eventually_multiplicative_padding_le_word d padding hpadding,
    eventually_signed_arithmetic_bounds d padding hpadding]
      with Y hK hl hD hDlog hb hAP hS hL hnt
  exact multiplicative_remainder_bits_budget_at d padding Y hK hl hD hDlog hb hAP hS hL hnt

/-- Quantitative decay of the true signed V/Q/Ecap entropy, in bits per retained symbol. -/
theorem multiplicative_mean_remainder_entropy_rate (hpadding : 0≤padding) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y in atTop,
      multiplicativeMeanRemainderEntropy d padding Y /
        (((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y)≤
          C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  refine ⟨LambertDigits.Rates.Arithmetic.remainderRateConstant 104,
    LambertDigits.Rates.Arithmetic.remainderRateConstant_pos (by norm_num),?_⟩
  filter_upwards [multiplicative_remainder_bits_budget_eventually d padding hpadding,
    LambertDigits.Rates.Arithmetic.literal_remainder_budget_le_rate d 104 (by norm_num)] with Y hq hr
  exact hq.2.trans hr

/-- The same genuine bit entropy with the explicit scalar coefficient retained. -/
theorem multiplicative_mean_remainder_entropy_explicit_rate (hpadding : 0≤padding) :
    ∀ᶠ Y in atTop,
      multiplicativeMeanRemainderEntropy d padding Y /
        (((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y)≤
          LambertDigits.Rates.Arithmetic.remainderRateConstant 104*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  filter_upwards [multiplicative_remainder_bits_budget_eventually d padding hpadding,
    LambertDigits.Rates.Arithmetic.literal_remainder_budget_le_rate d 104 (by norm_num)] with Y hq hr
  exact hq.2.trans hr

end LambertDigits.Rates.Pisot.Arithmetic

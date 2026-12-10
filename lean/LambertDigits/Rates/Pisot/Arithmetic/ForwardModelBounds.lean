import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Rates.Pisot.Arithmetic.ScaleBounds

/-! The genuine forward count-law error at optimized signed parameters.
The window is bounded by the full signed window; no equality between
separately chosen couplings is used. -/
noncomputable section
open Filter Finset Real LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

theorem forwardDimension_le_signed_card (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    multiplicativeD d padding Y * (multiplicativeLPrime d padding Y+1)+1 ≤
      (multiplicativeShifts d padding Y).card := by
  rw [multiplicative_shifts_card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by
    unfold multiplicativeLPrime
    omega)) 1

/-- The actual full forward vector has the literal sieve error. -/
theorem multiplicative_forward_model_bound (d : MStarDataDiv a) (padding : ℝ)
    (hpadding : 0 ≤ padding) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) :
    ∀ᶠ Y in atTop, ∀ s : Fin (LambertDigits.Rates.Arithmetic.Q d Y),
      countableTV (apLaw ((multiplicativeArithmeticData d padding theta pivot).counts Y)
        (multiplicativeN d padding Y) (LambertDigits.Rates.Arithmetic.Q d Y) s.val)
        ((multiplicativeArithmeticData d padding theta pivot).reference Y) ≤
          4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ :=
    LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts_model_uniform
  filter_upwards [(LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_ge_atTop N₀,
    (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_ge_atTop xi₀,
    LambertDigits.Rates.Arithmetic.lambda_le_loglog_N_eventually d,
    LambertDigits.Rates.Arithmetic.Q_le_N_rpow_eventually d (by norm_num : (0 : ℝ)<1/8),
    eventually_window_card_le_cube d padding hpadding,
    LambertDigits.Rates.Arithmetic.primes_model_conditions_eventually d]
      with Y hN hl hlog hQ hcard hp
  intro s
  have hdim : ((multiplicativeD d padding Y * (multiplicativeLPrime d padding Y+1)+1 : ℕ):ℝ)
      ≤ multiplicativeLambda d padding Y ^ (3 : ℕ) :=
    (Nat.cast_le.mpr (forwardDimension_le_signed_card d padding Y)).trans hcard
  exact hmodel (multiplicativeN d padding Y) (multiplicativeLambda d padding Y)
    hN hl hlog (LambertDigits.Rates.Arithmetic.Q d Y) (LambertDigits.Rates.Arithmetic.Q_pos d Y) hQ
    _ (multiplicativePrimes d padding Y) hdim hp s

/-- Averaging the actual forward residue laws preserves the same error. -/
theorem multiplicative_forward_meanTV_bound (d : MStarDataDiv a) (padding : ℝ)
    (hpadding : 0 ≤ padding) (theta : ℕ → ℝ) (pivot : multiplicativePivotSelection d padding) :
    ∀ᶠ Y in atTop, (multiplicativeArithmeticData d padding theta pivot).meanTV Y ≤
      4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
  filter_upwards [multiplicative_forward_model_bound d padding hpadding theta pivot] with Y hY
  have hq : (LambertDigits.Rates.Arithmetic.Q d Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (LambertDigits.Rates.Arithmetic.Q_pos d Y).ne'
  have hs : (∑ s ∈ range (LambertDigits.Rates.Arithmetic.Q d Y),
      countableTV (apLaw ((multiplicativeArithmeticData d padding theta pivot).counts Y)
        (multiplicativeN d padding Y) (LambertDigits.Rates.Arithmetic.Q d Y) s)
        ((multiplicativeArithmeticData d padding theta pivot).reference Y)) ≤
      ∑ _s ∈ range (LambertDigits.Rates.Arithmetic.Q d Y), 4 / multiplicativeLambda d padding Y ^ (4 : ℕ) :=
    sum_le_sum (fun s hs => hY ⟨s, mem_range.mp hs⟩)
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (LambertDigits.Rates.Arithmetic.Q d Y) :
    (0:ℝ)≤LambertDigits.Rates.Arithmetic.Q d Y)
  simpa only [ModelData.meanTV, ModelData.scale, multiplicativeArithmeticData,
    modulus_eq_active, multiplicativeN, LambertDigits.Rates.Arithmetic.N, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hq] using hd

#print axioms multiplicative_forward_meanTV_bound
end LambertDigits.Rates.Pisot.Arithmetic

import LambertDigits.Rates.Pisot.Arithmetic.Parameters
import LambertDigits.Rates.BasicRates
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned
import LambertDigits.Normality.Divergence.ModelGeometry
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly

/-! Geometry of the actual signed Pisot window, on the divergent active scale. -/
noncomputable section
open Filter Finset Real LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- Actual optimized signed source geometry. -/
theorem eventually_modulus_le_sample_rpow (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ Y : ℕ in atTop,
      (frameworkModulus (multiplicativeD d padding Y) : ℝ) ≤
        (multiplicativeN d padding Y : ℝ) ^ epsilon := by
  simpa only [modulus_eq_active] using LambertDigits.Rates.Arithmetic.Q_le_N_rpow_eventually d hepsilon

/-- Actual optimized signed source geometry. -/
theorem eventually_lambda_le_loglog_sample (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      multiplicativeLambda d padding Y ≤ 2 * log (log (multiplicativeN d padding Y : ℝ)) := LambertDigits.Rates.Arithmetic.lambda_le_loglog_N_eventually d

/-- Actual optimized signed source geometry. -/
theorem eventually_prime_conditions (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ multiplicativePrimes d padding Y,
      p.Prime ∧ multiplicativeLambda d padding Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (multiplicativeN d padding Y : ℝ) ^
          ((multiplicativeLambda d padding Y ^ (4 : ℕ))⁻¹) ∧
        p.Coprime (frameworkModulus (multiplicativeD d padding Y)) := by
  simpa only [modulus_eq_active] using LambertDigits.Rates.Arithmetic.primes_model_conditions_eventually d

/-- Actual optimized signed source geometry. -/
theorem padding_div_lambda_tendsto (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => (multiplicativeH d padding Y : ℝ) / multiplicativeLambda d padding Y)
      atTop (𝓝 padding) := by
  have hreal : Tendsto (fun x : ℝ => (⌈padding * x⌉₊ : ℝ) / x)
      atTop (𝓝 padding) := by
    apply LambertDigits.Foundations.Entropy.natCeil_rate tendsto_id
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [id_eq]
      field_simp
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hpadding hx
  exact hreal.comp (LambertDigits.Rates.Arithmetic.lambda_tendsto d)

/-- Actual optimized signed source geometry. -/
theorem padding_div_wordLength_tendsto_zero (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => (multiplicativeH d padding Y : ℝ) / multiplicativeEll d padding Y)
      atTop (𝓝 0) := by
  have h := (padding_div_lambda_tendsto d padding hpadding).mul
    (Exponential.ActiveParameters.lambda_div_ell_tendsto_zero d)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_gt_atTop 0]
    with Y hY
  change (multiplicativeH d padding Y : ℝ) / multiplicativeLambda d padding Y *
    (multiplicativeLambda d padding Y / multiplicativeEll d padding Y) = _
  change 0 < multiplicativeLambda d padding Y at hY
  field_simp

/-- Actual optimized signed source geometry. -/
theorem readingLength_div_lambda_sq_tendsto_one (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => ((multiplicativeEll d padding Y + 2 * multiplicativeH d padding Y + 2 : ℕ) : ℝ) /
      multiplicativeLambda d padding Y ^ (2 : ℕ)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp (LambertDigits.Rates.Arithmetic.lambda_tendsto d)
  have hH := (padding_div_lambda_tendsto d padding hpadding).mul hi
  have hh := (Exponential.ActiveParameters.ell_div_lambda_sq_tendsto_one d).add
    ((hH.const_mul 2).add ((hi.mul hi).const_mul 2))
  norm_num only [mul_zero, zero_add, add_zero] at hh
  apply hh.congr'
  filter_upwards [(LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_gt_atTop 0]
    with Y hY
  change (multiplicativeEll d padding Y : ℝ) / multiplicativeLambda d padding Y ^ 2 +
    (2 * ((multiplicativeH d padding Y : ℝ) / multiplicativeLambda d padding Y * (multiplicativeLambda d padding Y)⁻¹) +
      2 * ((multiplicativeLambda d padding Y)⁻¹ * (multiplicativeLambda d padding Y)⁻¹)) = _
  push_cast
  field_simp
  ring

/-- Actual optimized signed source geometry. -/
theorem eventually_readingLength_le_two_lambda_sq (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeEll d padding Y + 2 * multiplicativeH d padding Y + 2 : ℕ) : ℝ) ≤
        2 * multiplicativeLambda d padding Y ^ (2 : ℕ) := by
  filter_upwards [(readingLength_div_lambda_sq_tendsto_one d padding hpadding).eventually_le_const
    (by norm_num : (1 : ℝ) < 2),
    (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_gt_atTop 0] with Y hY hl
  exact (div_le_iff₀ (sq_pos_of_pos hl)).mp hY

/-- Actual optimized signed source geometry. -/
theorem eventually_window_card_le_cube (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts d padding Y).card : ℝ) ≤ multiplicativeLambda d padding Y ^ (3 : ℕ) := by
  filter_upwards [eventually_readingLength_le_two_lambda_sq d padding hpadding,
    LambertDigits.Rates.Arithmetic.D_le_quarter_lambda_eventually d] with Y hlen hD
  have hl := d.activeScale_ge_two (Y : ℝ)
  change (multiplicativeD d padding Y : ℝ) ≤ multiplicativeLambda d padding Y / 4 at hD
  have hmul := mul_le_mul hD hlen (by positivity)
    (by positivity : 0 ≤ multiplicativeLambda d padding Y / 4)
  rw [multiplicative_shifts_card]
  push_cast at hmul ⊢
  change 2 ≤ multiplicativeLambda d padding Y at hl
  nlinarith [sq_nonneg (multiplicativeLambda d padding Y - 2)]

/-- Actual optimized signed source geometry. -/
theorem eventually_window_diameter_lt (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ t ∈ multiplicativeShifts d padding Y,
      ∀ u ∈ multiplicativeShifts d padding Y,
        |(t : ℝ) - u| < multiplicativeLambda d padding Y ^ (12 : ℕ) := by
  filter_upwards [eventually_window_card_le_cube d padding hpadding,
    (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_gt_atTop 1]
    with Y hcard hl t ht u hu
  have hdiam := multiplicative_shifts_diameter d padding Y ht hu
  have hdiamcard : |(t : ℝ) - u| ≤ ((multiplicativeShifts d padding Y).card : ℝ) := by
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact (hdiamcard.trans hcard).trans_lt (pow_lt_pow_right₀ hl (by decide : 3 < 12))

/-- Actual optimized signed source geometry. -/
theorem eventually_window_card_le_word_mass (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts d padding Y).card : ℝ) ≤
        10 * ((dilations (multiplicativeD d padding Y)).card : ℝ) * multiplicativeEll d padding Y := by
  filter_upwards [eventually_readingLength_le_two_lambda_sq d padding hpadding,
    (Exponential.ActiveParameters.ell_tendsto d).eventually_ge_atTop 1] with Y hlen hell
  have hf := Nat.lt_floor_add_one (multiplicativeLambda d padding Y ^ 2)
  change multiplicativeLambda d padding Y ^ 2 < (multiplicativeEll d padding Y : ℝ) + 1 at hf
  have he : (1 : ℝ) ≤ multiplicativeEll d padding Y := by exact_mod_cast hell
  have hlen4 : ((multiplicativeEll d padding Y + 2 * multiplicativeH d padding Y + 2 : ℕ) : ℝ) ≤
      4 * (multiplicativeEll d padding Y : ℝ) := by linarith
  have hD : 1 ≤ multiplicativeD d padding Y := LambertDigits.Rates.Arithmetic.D_pos d Y
  have hd : (1 : ℝ) ≤ multiplicativeD d padding Y := by exact_mod_cast hD
  have hm : multiplicativeD d padding Y ≤ 2 * (dilations (multiplicativeD d padding Y)).card := by
    rw [dilations, Nat.card_Ioc]
    omega
  have hmr : (multiplicativeD d padding Y : ℝ) ≤ 2 * ((dilations (multiplicativeD d padding Y)).card : ℝ) := by
    exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_left hlen4 (Nat.cast_nonneg (multiplicativeD d padding Y) : (0 : ℝ) ≤ _)
  have hpm := mul_le_mul_of_nonneg_right hmr (show (0 : ℝ) ≤ multiplicativeEll d padding Y by positivity)
  rw [multiplicative_shifts_card]
  push_cast at hp ⊢
  nlinarith [mul_le_mul hd he (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ multiplicativeD d padding Y)]

/-- Actual optimized signed source geometry. -/
theorem eventually_cut_lengths (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, multiplicativeLPrime d padding Y + 2 ≤ Y := by
  have hs := LambertDigits.Rates.Arithmetic.lambda_pow_div_Y_rpow_tendsto_zero d 2 (ε := 1) (by norm_num)
  filter_upwards [eventually_readingLength_le_two_lambda_sq d padding hpadding,
    hs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℕ)] with Y hlen hsmall hY
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  simp only [rpow_one] at hsmall
  have h := (div_le_iff₀ hy).mp hsmall
  have hR : (multiplicativeLPrime d padding Y + 2 : ℝ) ≤ Y := by
    unfold multiplicativeLPrime
    push_cast at hlen ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) (multiplicativeH d padding Y)]
  exact_mod_cast hR

/-- Actual optimized signed source geometry. -/
theorem eventually_signed_arithmetic_bounds (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ s ∈ range (frameworkModulus (multiplicativeD d padding Y)),
      ∀ t ∈ multiplicativeShifts d padding Y,
        ∀ n ∈ apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s,
          2 ≤ (n : ℤ) + t ∧ LambertDigits.Pisot.Transfer.signedArithmeticValue n t ≤ 3 * multiplicativeN d padding Y := by
  filter_upwards [eventually_cut_lengths d padding hpadding] with Y hlen
  have hD : 1 ≤ multiplicativeD d padding Y := LambertDigits.Rates.Arithmetic.D_pos d Y
  change multiplicativeEll d padding Y + multiplicativeH d padding Y + 2 ≤ Y at hlen
  intro s _ t ht n hn
  have hnrange := mem_Ioc.mp (mem_filter.mp hn).1
  have hleft : (multiplicativeH d padding Y + 1) * multiplicativeD d padding Y + 1 ≤ multiplicativeN d padding Y := by
    have hh : multiplicativeH d padding Y + 2 ≤ Y := by omega
    have hm := Nat.mul_le_mul_left (multiplicativeD d padding Y) hh
    change (multiplicativeH d padding Y + 1) * multiplicativeD d padding Y + 1 ≤ multiplicativeD d padding Y * Y
    nlinarith
  have hright : multiplicativeD d padding Y *
      (multiplicativeEll d padding Y + multiplicativeH d padding Y + 1) ≤ multiplicativeN d padding Y := by
    exact Nat.mul_le_mul_left _ (by omega)
  have htlo := (mem_Icc.mp ht).1
  have hthi := (mem_Icc.mp ht).2
  change -((((multiplicativeH d padding Y + 1) * multiplicativeD d padding Y : ℕ) : ℤ)) ≤ t at htlo
  change t ≤ (((multiplicativeD d padding Y *
    (multiplicativeEll d padding Y + multiplicativeH d padding Y + 1) : ℕ) : ℤ)) at hthi
  have hnlo : (multiplicativeN d padding Y : ℤ) < n := by exact_mod_cast hnrange.1
  have hnhi : (n : ℤ) ≤ 2 * multiplicativeN d padding Y := by exact_mod_cast hnrange.2
  have hleftZ : (((multiplicativeH d padding Y + 1) * multiplicativeD d padding Y : ℕ) : ℤ) + 1 ≤
      multiplicativeN d padding Y := by exact_mod_cast hleft
  have hrightZ : (((multiplicativeD d padding Y *
      (multiplicativeEll d padding Y + multiplicativeH d padding Y + 1) : ℕ) : ℤ)) ≤
        multiplicativeN d padding Y := by exact_mod_cast hright
  have htwo : 2 ≤ (n : ℤ) + t := by omega
  refine ⟨htwo, ?_⟩
  have hupper : (n : ℤ) + t ≤ 3 * multiplicativeN d padding Y := by omega
  have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast (show 0 ≤ (n : ℤ) + t by omega)
  omega

/-- Actual optimized signed source geometry. -/
theorem modulus_div_sample_tendsto_zero (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => (frameworkModulus (multiplicativeD d padding Y) : ℝ) /
      (multiplicativeN d padding Y : ℝ)) atTop (𝓝 0) := by
  simpa only [modulus_eq_active] using LambertDigits.Rates.Arithmetic.Q_div_N_tendsto_zero d

/-- Actual optimized signed source geometry. -/
theorem modulus_add_dilation_div_sample_tendsto_zero (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => ((frameworkModulus (multiplicativeD d padding Y) : ℝ) + multiplicativeD d padding Y) /
      (multiplicativeN d padding Y : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun Y : ℕ => 1 / (Y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun Y => (multiplicativeD d padding Y : ℝ) /
      (multiplicativeN d padding Y : ℝ)) atTop (𝓝 0) := by
    apply hinv.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with Y hY
    have hDr : (multiplicativeD d padding Y : ℝ) ≠ 0 := by
      exact_mod_cast (LambertDigits.Rates.Arithmetic.D_pos d Y).ne'
    change 1 / (Y : ℝ) = (multiplicativeD d padding Y : ℝ) /
      ((multiplicativeD d padding Y * Y : ℕ) : ℝ)
    push_cast
    field_simp
  simpa only [add_div, add_zero] using (modulus_div_sample_tendsto_zero d padding hpadding).add hD

/-- Actual optimized signed source geometry. -/
theorem window_card_div_rpow_tendsto_zero (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Tendsto (fun Y => ((multiplicativeShifts d padding Y).card : ℝ) /
      (Y : ℝ) ^ epsilon) atTop (𝓝 0) := by
  apply nat_loglog_polynomial_div_rpow_tendsto_zero
    (fun Y => (multiplicativeShifts d padding Y).card) (by norm_num : (0 : ℝ) ≤ 8) 3 hepsilon
  filter_upwards [eventually_window_card_le_cube d padding hpadding,
    d.eventually_activeScale_nat_le_loglog] with Y hcard hA
  have hpow := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hA 3
  change multiplicativeLambda d padding Y ^ 3 ≤
    (2 * profileTailLogLog Y) ^ 3 at hpow
  norm_num only [mul_pow, pow_succ, pow_zero] at hpow
  nlinarith [hcard]

/-- Actual optimized signed source geometry. -/
theorem eventually_window_abs_le_sqrt_sample (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ t ∈ multiplicativeShifts d padding Y,
      |(t : ℝ)| ≤ sqrt (multiplicativeN d padding Y : ℝ) := by
  have hlim := window_card_div_rpow_tendsto_zero d padding hpadding (1 / 2) (by norm_num)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (0 : ℕ)] with Y hlim hY t ht
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hcard : ((multiplicativeShifts d padding Y).card : ℝ) ≤ sqrt (Y : ℝ) := by
    rw [← sqrt_eq_rpow] at hlim
    simpa only [one_mul] using (div_le_iff₀ (sqrt_pos.2 hYpos)).mp hlim
  have hD := LambertDigits.Rates.Arithmetic.D_pos d Y
  have hYN : Y ≤ multiplicativeN d padding Y := by
    change Y ≤ multiplicativeD d padding Y * Y
    nlinarith
  have habs := multiplicative_shifts_diameter d padding Y ht
    (multiplicative_shifts_zero_mem d padding Y)
  have htoCard : |(t : ℝ)| ≤ ((multiplicativeShifts d padding Y).card : ℝ) := by
    simp only [Int.cast_zero, sub_zero] at habs
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact htoCard.trans (hcard.trans (sqrt_le_sqrt (by exact_mod_cast hYN)))

/-- Actual optimized signed source geometry. -/
theorem sieveError_tendsto_zero (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    Tendsto (fun Y => 4 / multiplicativeLambda d padding Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
        (LambertDigits.Rates.Arithmetic.lambda_tendsto d))).const_mul 4
#print axioms modulus_eq_active
#print axioms eventually_modulus_le_sample_rpow
#print axioms eventually_lambda_le_loglog_sample
#print axioms eventually_prime_conditions
#print axioms padding_div_lambda_tendsto
#print axioms padding_div_wordLength_tendsto_zero
#print axioms readingLength_div_lambda_sq_tendsto_one
#print axioms eventually_readingLength_le_two_lambda_sq
#print axioms eventually_window_card_le_cube
#print axioms eventually_window_diameter_lt
#print axioms eventually_window_card_le_word_mass
#print axioms eventually_cut_lengths
#print axioms eventually_signed_arithmetic_bounds
#print axioms modulus_div_sample_tendsto_zero
#print axioms modulus_add_dilation_div_sample_tendsto_zero
#print axioms window_card_div_rpow_tendsto_zero
#print axioms eventually_window_abs_le_sqrt_sample
#print axioms sieveError_tendsto_zero
end LambertDigits.Rates.Pisot.Arithmetic

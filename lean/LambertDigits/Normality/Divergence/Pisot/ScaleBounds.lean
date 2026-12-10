import LambertDigits.Normality.Divergence.Pisot.Parameters
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned
import LambertDigits.Normality.Divergence.ModelGeometry
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly

/-! Geometry of the actual signed Pisot window, on the divergent active scale. -/
noncomputable section
open Filter Finset Real LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), exact identification of the signed source modulus. -/
theorem modulus_eq_active (d : MStarDataDiv a) (Y : ℕ) :
    frameworkModulus (multiplicativeD d Y) = d.modulusNat Y :=
  framework_modulus_eq_dilation_crt_modulus _

/-- Paper: par:orders, the signed source modulus is subpower.
-/
theorem eventually_modulus_le_sample_rpow (d : MStarDataDiv a)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ Y : ℕ in atTop,
      (frameworkModulus (multiplicativeD d Y) : ℝ) ≤
        (multiplicativeN d Y : ℝ) ^ epsilon := by
  simpa only [modulus_eq_active] using d.eventually_modulusNat_le_sampleSize_rpow epsilon hepsilon

/-- Paper: lem:model (Lemma F.6), the active scale obeys the signed-model logarithmic bound. -/
theorem eventually_lambda_le_loglog_sample (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      multiplicativeLambda d Y ≤ 2 * log (log (multiplicativeN d Y : ℝ)) :=
  d.eventually_activeScale_le_loglog_sampleSize

/-- Paper: lem:model (Lemma F.6), all prime conditions for the signed source hold eventually. -/
theorem eventually_prime_conditions (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ multiplicativePrimes d Y,
      p.Prime ∧ multiplicativeLambda d Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (multiplicativeN d Y : ℝ) ^
          ((multiplicativeLambda d Y ^ (4 : ℕ))⁻¹) ∧
        p.Coprime (frameworkModulus (multiplicativeD d Y)) := by
  simpa only [modulus_eq_active, multiplicativePrimes, multiplicativeLambda,
    Exponential.ActiveParameters.primes, Exponential.ActiveParameters.lambda] using
    d.eventually_activePrime_model_conditions

/-- Paper: par:orders, the actual signed padding has linear active size.
-/
theorem padding_div_lambda_tendsto (d : MStarDataDiv a) :
    Tendsto (fun Y => (multiplicativeH d Y : ℝ) / multiplicativeLambda d Y)
      atTop (𝓝 (4 / (d.tailExponent * log 2))) := by
  have heta := d.tailExponent_pos
  have hc : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hreal : Tendsto (fun x : ℝ => (⌈4 * x / (d.tailExponent * log 2)⌉₊ : ℝ) / x)
      atTop (𝓝 (4 / (d.tailExponent * log 2))) := by
    apply LambertDigits.Foundations.Entropy.natCeil_rate tendsto_id
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [id_eq]
      field_simp
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
  exact hreal.comp (Exponential.ActiveParameters.lambda_tendsto d)

/-- Paper: par:orders, signed padding is negligible relative to word length.
-/
theorem padding_div_wordLength_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => (multiplicativeH d Y : ℝ) / multiplicativeEll d Y)
      atTop (𝓝 0) := by
  have h := (padding_div_lambda_tendsto d).mul
    (Exponential.ActiveParameters.lambda_div_ell_tendsto_zero d)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [(Exponential.ActiveParameters.lambda_tendsto d).eventually_gt_atTop 0]
    with Y hY
  field_simp

/-- Paper: par:orders, the entire signed reading length has the same quadratic scale.
-/
theorem readingLength_div_lambda_sq_tendsto_one (d : MStarDataDiv a) :
    Tendsto (fun Y => ((multiplicativeEll d Y + 2 * multiplicativeH d Y + 2 : ℕ) : ℝ) /
      multiplicativeLambda d Y ^ (2 : ℕ)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp (Exponential.ActiveParameters.lambda_tendsto d)
  have hH := (padding_div_lambda_tendsto d).mul hi
  have hh := (Exponential.ActiveParameters.ell_div_lambda_sq_tendsto_one d).add
    ((hH.const_mul 2).add ((hi.mul hi).const_mul 2))
  norm_num only [mul_zero, zero_add, add_zero] at hh
  apply hh.congr'
  filter_upwards [(Exponential.ActiveParameters.lambda_tendsto d).eventually_gt_atTop 0]
    with Y hY
  change (multiplicativeEll d Y : ℝ) / multiplicativeLambda d Y ^ 2 +
    (2 * ((multiplicativeH d Y : ℝ) / multiplicativeLambda d Y * (multiplicativeLambda d Y)⁻¹) +
      2 * ((multiplicativeLambda d Y)⁻¹ * (multiplicativeLambda d Y)⁻¹)) = _
  push_cast
  field_simp
  ring

/-- Paper: par:orders, a uniform bound for the complete signed reading length.
-/
theorem eventually_readingLength_le_two_lambda_sq (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeEll d Y + 2 * multiplicativeH d Y + 2 : ℕ) : ℝ) ≤
        2 * multiplicativeLambda d Y ^ (2 : ℕ) := by
  filter_upwards [(readingLength_div_lambda_sq_tendsto_one d).eventually_le_const
    (by norm_num : (1 : ℝ) < 2),
    (Exponential.ActiveParameters.lambda_tendsto d).eventually_gt_atTop 0] with Y hY hl
  exact (div_le_iff₀ (sq_pos_of_pos hl)).mp hY

/-- Paper: lem:model (Lemma F.6), the signed prime-count vector has cubic active dimension. -/
theorem eventually_window_card_le_cube (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts d Y).card : ℝ) ≤ multiplicativeLambda d Y ^ (3 : ℕ) := by
  filter_upwards [eventually_readingLength_le_two_lambda_sq d,
    d.eventually_dilationNat_le_quarter_scale] with Y hlen hD
  have hl := d.activeScale_ge_two (Y : ℝ)
  change (multiplicativeD d Y : ℝ) ≤ multiplicativeLambda d Y / 4 at hD
  have hmul := mul_le_mul hD hlen (by positivity)
    (by positivity : 0 ≤ multiplicativeLambda d Y / 4)
  rw [multiplicative_shifts_card]
  push_cast at hmul ⊢
  change 2 ≤ multiplicativeLambda d Y at hl
  nlinarith [sq_nonneg (multiplicativeLambda d Y - 2)]

/-- Paper: lem:model (Lemma F.6), distinct signed offsets cannot collide modulo a model prime. -/
theorem eventually_window_diameter_lt (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ t ∈ multiplicativeShifts d Y,
      ∀ u ∈ multiplicativeShifts d Y,
        |(t : ℝ) - u| < multiplicativeLambda d Y ^ (12 : ℕ) := by
  filter_upwards [eventually_window_card_le_cube d,
    (Exponential.ActiveParameters.lambda_tendsto d).eventually_gt_atTop 1]
    with Y hcard hl t ht u hu
  have hdiam := multiplicative_shifts_diameter d Y ht hu
  have hdiamcard : |(t : ℝ) - u| ≤ ((multiplicativeShifts d Y).card : ℝ) := by
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact (hdiamcard.trans hcard).trans_lt (pow_lt_pow_right₀ hl (by decide : 3 < 12))

/-- Paper: lem:rest (Lemma F.2), total signed record size is controlled by the true card denominator. -/
theorem eventually_window_card_le_word_mass (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      ((multiplicativeShifts d Y).card : ℝ) ≤
        10 * ((dilations (multiplicativeD d Y)).card : ℝ) * multiplicativeEll d Y := by
  filter_upwards [eventually_readingLength_le_two_lambda_sq d,
    (Exponential.ActiveParameters.ell_tendsto d).eventually_ge_atTop 1] with Y hlen hell
  have hf := Nat.lt_floor_add_one (multiplicativeLambda d Y ^ 2)
  change multiplicativeLambda d Y ^ 2 < (multiplicativeEll d Y : ℝ) + 1 at hf
  have he : (1 : ℝ) ≤ multiplicativeEll d Y := by exact_mod_cast hell
  have hlen4 : ((multiplicativeEll d Y + 2 * multiplicativeH d Y + 2 : ℕ) : ℝ) ≤
      4 * (multiplicativeEll d Y : ℝ) := by linarith
  have hD : 1 ≤ multiplicativeD d Y := d.dilationNat_pos Y
  have hd : (1 : ℝ) ≤ multiplicativeD d Y := by exact_mod_cast hD
  have hm : multiplicativeD d Y ≤ 2 * (dilations (multiplicativeD d Y)).card := by
    rw [dilations, Nat.card_Ioc]
    omega
  have hmr : (multiplicativeD d Y : ℝ) ≤ 2 * ((dilations (multiplicativeD d Y)).card : ℝ) := by
    exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_left hlen4 (Nat.cast_nonneg (multiplicativeD d Y) : (0 : ℝ) ≤ _)
  have hpm := mul_le_mul_of_nonneg_right hmr (show (0 : ℝ) ≤ multiplicativeEll d Y by positivity)
  rw [multiplicative_shifts_card]
  push_cast at hp ⊢
  nlinarith [mul_le_mul hd he (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ multiplicativeD d Y)]

/-- Paper: thm:J (Theorem 7.1), the full signed cut fits in every sufficiently large sample. -/
theorem eventually_cut_lengths (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, multiplicativeLPrime d Y + 2 ≤ Y := by
  filter_upwards [(d.truncationLengthNat_div_scale_tendsto_zero (by norm_num : 2 ≤ 2)).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (4 : ℕ)] with Y hJ hY
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYr : (4 : ℝ) ≤ Y := by exact_mod_cast hY
  have hb := (div_le_iff₀ hYpos).mp hJ
  have hj : (d.truncationLengthNat 2 Y : ℝ) + 2 ≤ (Y : ℝ) := by linarith
  exact_mod_cast hj

/-- Paper: thm:J (Theorem 7.1), every signed coefficient argument lies in the actual 3N cutoff. -/
theorem eventually_signed_arithmetic_bounds (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ s ∈ range (frameworkModulus (multiplicativeD d Y)),
      ∀ t ∈ multiplicativeShifts d Y,
        ∀ n ∈ apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s,
          2 ≤ (n : ℤ) + t ∧ LambertDigits.Pisot.Transfer.signedArithmeticValue n t ≤ 3 * multiplicativeN d Y := by
  filter_upwards [eventually_cut_lengths d] with Y hlen
  have hD : 1 ≤ multiplicativeD d Y := d.dilationNat_pos Y
  change multiplicativeEll d Y + multiplicativeH d Y + 2 ≤ Y at hlen
  intro s _ t ht n hn
  have hnrange := mem_Ioc.mp (mem_filter.mp hn).1
  have hleft : (multiplicativeH d Y + 1) * multiplicativeD d Y + 1 ≤ multiplicativeN d Y := by
    have hh : multiplicativeH d Y + 2 ≤ Y := by omega
    have hm := Nat.mul_le_mul_left (multiplicativeD d Y) hh
    change (multiplicativeH d Y + 1) * multiplicativeD d Y + 1 ≤ multiplicativeD d Y * Y
    nlinarith
  have hright : multiplicativeD d Y *
      (multiplicativeEll d Y + multiplicativeH d Y + 1) ≤ multiplicativeN d Y := by
    exact Nat.mul_le_mul_left _ (by omega)
  have htlo := (mem_Icc.mp ht).1
  have hthi := (mem_Icc.mp ht).2
  change -((((multiplicativeH d Y + 1) * multiplicativeD d Y : ℕ) : ℤ)) ≤ t at htlo
  change t ≤ (((multiplicativeD d Y *
    (multiplicativeEll d Y + multiplicativeH d Y + 1) : ℕ) : ℤ)) at hthi
  have hnlo : (multiplicativeN d Y : ℤ) < n := by exact_mod_cast hnrange.1
  have hnhi : (n : ℤ) ≤ 2 * multiplicativeN d Y := by exact_mod_cast hnrange.2
  have hleftZ : (((multiplicativeH d Y + 1) * multiplicativeD d Y : ℕ) : ℤ) + 1 ≤
      multiplicativeN d Y := by exact_mod_cast hleft
  have hrightZ : (((multiplicativeD d Y *
      (multiplicativeEll d Y + multiplicativeH d Y + 1) : ℕ) : ℤ)) ≤
        multiplicativeN d Y := by exact_mod_cast hright
  have htwo : 2 ≤ (n : ℤ) + t := by omega
  refine ⟨htwo, ?_⟩
  have hupper : (n : ℤ) + t ≤ 3 * multiplicativeN d Y := by omega
  have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast (show 0 ≤ (n : ℤ) + t by omega)
  omega

/-- Paper: par:orders, the signed source modulus is negligible.
-/
theorem modulus_div_sample_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => (frameworkModulus (multiplicativeD d Y) : ℝ) /
      (multiplicativeN d Y : ℝ)) atTop (𝓝 0) := by
  simpa only [modulus_eq_active, multiplicativeN, Exponential.ActiveParameters.N,
    MStarDataDiv.activeSampleSizeNat, MStarDataDiv.dilationNat] using
    d.modulusNat_div_sampleSize_tendsto_zero

/-- Paper: par:orders, signed boundary cells have negligible density.
-/
theorem modulus_add_dilation_div_sample_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => ((frameworkModulus (multiplicativeD d Y) : ℝ) + multiplicativeD d Y) /
      (multiplicativeN d Y : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun Y : ℕ => 1 / (Y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun Y => (multiplicativeD d Y : ℝ) /
      (multiplicativeN d Y : ℝ)) atTop (𝓝 0) := by
    apply hinv.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with Y hY
    have hDr : (multiplicativeD d Y : ℝ) ≠ 0 := by
      exact_mod_cast (d.dilationNat_pos Y).ne'
    change 1 / (Y : ℝ) = (multiplicativeD d Y : ℝ) /
      ((multiplicativeD d Y * Y : ℕ) : ℝ)
    push_cast
    field_simp
  simpa only [add_div, add_zero] using (modulus_div_sample_tendsto_zero d).add hD

/-- Paper: lem:model (Lemma F.6), every positive sample power dominates the full signed vector. -/
theorem window_card_div_rpow_tendsto_zero (d : MStarDataDiv a)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Tendsto (fun Y => ((multiplicativeShifts d Y).card : ℝ) /
      (Y : ℝ) ^ epsilon) atTop (𝓝 0) := by
  apply nat_loglog_polynomial_div_rpow_tendsto_zero
    (fun Y => (multiplicativeShifts d Y).card) (by norm_num : (0 : ℝ) ≤ 8) 3 hepsilon
  filter_upwards [eventually_window_card_le_cube d,
    d.eventually_activeScale_nat_le_loglog] with Y hcard hA
  have hpow := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hA 3
  change multiplicativeLambda d Y ^ 3 ≤
    (2 * profileTailLogLog Y) ^ 3 at hpow
  norm_num only [mul_pow, pow_succ, pow_zero] at hpow
  nlinarith [hcard]

/-- Paper: thm:J (Theorem 7.1), the entire signed reading interval lies in the square-root sample window. -/
theorem eventually_window_abs_le_sqrt_sample (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ t ∈ multiplicativeShifts d Y,
      |(t : ℝ)| ≤ sqrt (multiplicativeN d Y : ℝ) := by
  have hlim := window_card_div_rpow_tendsto_zero d (1 / 2) (by norm_num)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (0 : ℕ)] with Y hlim hY t ht
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hcard : ((multiplicativeShifts d Y).card : ℝ) ≤ sqrt (Y : ℝ) := by
    rw [← sqrt_eq_rpow] at hlim
    simpa only [one_mul] using (div_le_iff₀ (sqrt_pos.2 hYpos)).mp hlim
  have hD := d.dilationNat_pos Y
  have hYN : Y ≤ multiplicativeN d Y := by
    change Y ≤ multiplicativeD d Y * Y
    nlinarith
  have habs := multiplicative_shifts_diameter d Y ht
    (multiplicative_shifts_zero_mem d Y)
  have htoCard : |(t : ℝ)| ≤ ((multiplicativeShifts d Y).card : ℝ) := by
    simp only [Int.cast_zero, sub_zero] at habs
    rw [multiplicative_shifts_card]
    push_cast
    linarith
  exact htoCard.trans (hcard.trans (sqrt_le_sqrt (by exact_mod_cast hYN)))

/-- Paper: lem:model (Lemma F.6), the actual signed one-colour sieve error vanishes. -/
theorem sieveError_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => 4 / multiplicativeLambda d Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
        (Exponential.ActiveParameters.lambda_tendsto d))).const_mul 4
#check @modulus_eq_active
#print axioms modulus_eq_active
#check @eventually_modulus_le_sample_rpow
#print axioms eventually_modulus_le_sample_rpow
#check @eventually_lambda_le_loglog_sample
#print axioms eventually_lambda_le_loglog_sample
#check @eventually_prime_conditions
#print axioms eventually_prime_conditions
#check @padding_div_lambda_tendsto
#print axioms padding_div_lambda_tendsto
#check @padding_div_wordLength_tendsto_zero
#print axioms padding_div_wordLength_tendsto_zero
#print axioms readingLength_div_lambda_sq_tendsto_one
#print axioms eventually_readingLength_le_two_lambda_sq
#print axioms eventually_window_card_le_cube
#print axioms eventually_window_diameter_lt
#print axioms eventually_window_card_le_word_mass
#print axioms eventually_cut_lengths
#print axioms eventually_signed_arithmetic_bounds
#check @modulus_div_sample_tendsto_zero
#print axioms modulus_div_sample_tendsto_zero
#check @modulus_add_dilation_div_sample_tendsto_zero
#print axioms modulus_add_dilation_div_sample_tendsto_zero
#check @window_card_div_rpow_tendsto_zero
#print axioms window_card_div_rpow_tendsto_zero
#check @eventually_window_abs_le_sqrt_sample
#print axioms eventually_window_abs_le_sqrt_sample
#check @sieveError_tendsto_zero
#print axioms sieveError_tendsto_zero
end LambertDigits.Normality.Divergence.Pisot

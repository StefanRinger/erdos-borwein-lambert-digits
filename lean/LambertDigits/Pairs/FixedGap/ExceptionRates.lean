import LambertDigits.Pairs.FixedGap.SquareExceptions
import LambertDigits.Pairs.FixedGap.OutsideOmega
import LambertDigits.Pairs.FixedGap.MeanEstimates
import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-! # The λ⁻⁵ rates of the actual arithmetic exceptions -/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), every fixed power of
log log u is negligible compared with every positive power of u. -/
theorem lambdaPowerDivRpowTendsto (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => LambertDigits.Correlation.Interface.lam u ^ k / u ^ a) atTop (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ => log u ^ k / u ^ a) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu hlam
    positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu hlam
    have hbound : LambertDigits.Correlation.Interface.lam u ≤ log u := log_le_self (log_pos hu).le
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam hbound k)
      (rpow_nonneg (by linarith) _)

/-- Paper: lem:sg-progressions (Lemma C.2), the cardinality of the
actual small-prime set is at most the integer cutoff P. -/
theorem smallPrimeCardBound (u : ℝ) : (smallPrimes u).card ≤ primeCutoff u := by
  rw [smallPrimesEqPrimesLE]
  exact LambertDigits.Resonance.ZeroBlocks.primesLE_card_le _

/-- Paper: lem:sg-progressions (Lemma C.2), the complete cap
exception sum is at most 4 λ⁻⁵, uniformly in W≤λ²⁵, s and the site h. -/
theorem capExceptionRateEventually :
    ∀ᶠ u : ℝ in atTop, ∀ W s h : ℕ, 0 < W → (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      (∑ p ∈ smallPrimes u, (W : ℝ) / u *
        ((divisibilityProgression u W s (p ^ valuationCap u p) h).card : ℝ)) ≤
          4 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
  have hsmall : Tendsto (fun u : ℝ => LambertDigits.Correlation.Interface.lam u ^ 42 / u) atTop (𝓝 0) := by
    simpa only [rpow_one] using lambdaPowerDivRpowTendsto 42 (a := 1) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), lambdaTendstoAtTop.eventually_ge_atTop 1,
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with u hu hlam hsmall
  intro W s h hW hWbound
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hcard : ((smallPrimes u).card : ℝ) ≤ 2 * LambertDigits.Correlation.Interface.lam u ^ 12 :=
    (by exact_mod_cast smallPrimeCardBound u : ((smallPrimes u).card : ℝ) ≤ primeCutoff u).trans
      (primeCutoffBounds hlam).2
  have hcard25 : ((smallPrimes u).card : ℝ) ≤ 2 * LambertDigits.Correlation.Interface.lam u ^ 25 :=
    hcard.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam (by decide : 12 ≤ 25))
      (by norm_num))
  have hfirst : (((smallPrimes u).card : ℝ) + W) / LambertDigits.Correlation.Interface.lam u ^ 30 ≤
      3 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
    calc
      _ ≤ (3 * LambertDigits.Correlation.Interface.lam u ^ 25) / LambertDigits.Correlation.Interface.lam u ^ 30 :=
        div_le_div_of_nonneg_right (by linarith) (pow_nonneg hlam0.le _)
      _ = _ := by field_simp
  have hsecond : ((smallPrimes u).card : ℝ) * ((W : ℝ) / u) ≤
      1 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
    calc
      _ ≤ (2 * LambertDigits.Correlation.Interface.lam u ^ 12) * (LambertDigits.Correlation.Interface.lam u ^ 25 / u) :=
        mul_le_mul hcard (div_le_div_of_nonneg_right hWbound hu.le) (by positivity)
          (by positivity)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hlam0 5)).mpr
        have he : (2 * LambertDigits.Correlation.Interface.lam u ^ 12) * (LambertDigits.Correlation.Interface.lam u ^ 25 / u) *
            LambertDigits.Correlation.Interface.lam u ^ 5 = 2 * (LambertDigits.Correlation.Interface.lam u ^ 42 / u) := by ring
        rw [he]
        linarith
  have hbound := (capExceptionSumBound hu hlam0 hW s h).trans (add_le_add hfirst hsecond)
  convert hbound using 1 <;> ring

/-- Paper: lem:sg-progressions (Lemma C.2), the actual large-square
exception is at most 2 λ⁻⁵ uniformly over every divisor W≤λ²⁵ of Q. -/
theorem squareExceptionRateEventually (h : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ W s : ℕ, 0 < W → W ∣ modelPeriod u →
      (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
      (W : ℝ) / u * ((squareException u W s h).card : ℝ) ≤
        2 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
  have hsmall : Tendsto (fun u : ℝ => sqrt 3 * LambertDigits.Correlation.Interface.lam u ^ 30 / sqrt u)
      atTop (𝓝 0) := by
    have ht := (lambdaPowerDivRpowTendsto 30 (a := 1 / 2) (by norm_num)).const_mul (sqrt 3)
    simpa only [mul_zero, sqrt_eq_rpow, mul_div_assoc] using ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (h : ℝ),
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with u hu hh hlam hsmall
  intro W s hW hWQ hWbound
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hPpos : (0 : ℝ) < primeCutoff u :=
    (pow_pos hlam0 12).trans_le (primeCutoffBounds hlam).1
  have hP : 0 < primeCutoff u := by exact_mod_cast hPpos
  have hfirst : (1 : ℝ) / primeCutoff u ≤ 1 / LambertDigits.Correlation.Interface.lam u ^ 5 :=
    one_div_le_one_div_of_le (pow_pos hlam0 5)
      ((pow_le_pow_right₀ hlam (by decide : 5 ≤ 12)).trans (primeCutoffBounds hlam).1)
  have hsecond : sqrt (3 * u) * ((W : ℝ) / u) ≤ 1 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
    apply (le_div_iff₀ (pow_pos hlam0 5)).mpr
    calc
      _ ≤ sqrt (3 * u) * (LambertDigits.Correlation.Interface.lam u ^ 25 / u) * LambertDigits.Correlation.Interface.lam u ^ 5 := by
        gcongr
      _ = sqrt 3 * LambertDigits.Correlation.Interface.lam u ^ 30 / sqrt u := by
        rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        calc
          _ = sqrt 3 * LambertDigits.Correlation.Interface.lam u ^ 30 * (sqrt u / u) := by ring
          _ = _ := by rw [sqrt_div_self']; ring
      _ ≤ 1 := hsmall
  have hbound := (squareExceptionMass hu hP hW hWQ s h hh).trans (add_le_add hfirst hsecond)
  convert hbound using 1 <;> ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.capExceptionRateEventually
#print axioms LambertDigits.Pairs.FixedGap.squareExceptionRateEventually

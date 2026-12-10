import LambertDigits.Rates.Effective.TotalMeanBudget
import LambertDigits.Rates.Effective.RealEntropyTransfer
import LambertDigits.Rates.Effective.MeanPrefixTransfer
import LambertDigits.Rates.Effective.Input

/-! # The common explicit integer-rate endpoint

`thm:rate`, `eq:rate-dyadic`, `eq:rate-deficit`,
`eq:rate-initial`. The same literal coefficient and
mass threshold control every later dyadic, entropy and prefix scale.
-/
noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Digits.Foundation.BinaryObstruction LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The one explicitly defined coefficient used in all three printed bounds. -/
def effectiveRateConstant (a B : ℕ) (κ : ℝ) : ℝ :=
  max (effectiveWordConstant (rateMeanBudgetConstant a B κ))
    (effectiveEntropyConstant B (rateMeanBudgetConstant a B κ))

/-- The one explicitly defined mass threshold used for all later scales.
It includes every Q1--Q5, tail, transfer and prefix reserve test. -/
def effectiveRateMassThreshold (d : MStarDataDiv a) (B : ℕ) (κ c0 : ℝ) : ℝ :=
  max (prefixMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0))
    (entropyMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0))

/-- The effective relative scale threshold in the supplied mass crossing. -/
def effectiveRateScaleThreshold (d : MStarDataDiv a) (B : ℕ) (κ c0 : ℝ)
    (crossing : ℝ → ℝ) : ℝ :=
  relativeScaleThreshold crossing (effectiveRateMassThreshold d B κ c0)

theorem effectiveRateConstant_pos (a B : ℕ) (κ : ℝ) :
    0 < effectiveRateConstant a B κ :=
  (effectiveWordConstant_pos _).trans_le (le_max_left _ _)

theorem word_threshold_le_effective (d : MStarDataDiv a) (B : ℕ) (κ c0 : ℝ) :
    wordMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0) ≤
      effectiveRateMassThreshold d B κ c0 := by
  have h := le_max_left
    (wordMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0))
    (sqrtMassWindowThreshold+2)
  have hh := le_max_left
    (prefixMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0))
    (entropyMassThreshold d B (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0))
  change _ ≤ effectiveRateMassThreshold d B κ c0 at hh
  unfold prefixMassThreshold at hh
  linarith

theorem scale_ge_three_of_effective_mass (d : MStarDataDiv a) (B : ℕ) (κ c0 Y : ℝ)
    (hmass : effectiveRateMassThreshold d B κ c0 ≤ activeMass d.P₀ Y) : 3 ≤ Y := by
  have hw := (word_threshold_le_effective d B κ c0).trans hmass
  have ha : arithmeticMassThreshold d B ≤ lambda d ⌊Y⌋₊ := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    change arithmeticMassThreshold d B ≤ activeMass d.P₀ (⌊Y⌋₊:ℝ)
    rwa [activeMass_natFloor]
  have hn := (lambda_large_scale d ⌊Y⌋₊ (mass_ge_4096 d B ⌊Y⌋₊ ha)).1
  have hY1 : 1 ≤ Y := (Nat.one_le_floor_iff Y).mp (by omega)
  have hf := Nat.floor_le (show 0 ≤ Y by linarith)
  have hnR : (3:ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hn
  linarith

/-- The genuine signed series satisfies the dyadic bound at every
real scale whose active mass exceeds the one explicit threshold. -/
theorem word_rate_of_mass (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {κ c0 : ℝ} (hκ : 2 ≤ κ) (hc0 : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → c0*(q:ℝ)^(-κ) ≤ |logRatio a B-(p:ℝ)/q|)
    (Y : ℝ) (hmass : effectiveRateMassThreshold d B κ c0 ≤ activeMass d.P₀ Y)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency (digitAt B (integerCoefficientSeries d.coeff B)) r Y w-1/(B:ℝ)^r| ≤
      effectiveRateConstant a B κ*wordRate (activeNu d Y) := by
  have h := real_word_rate_of_mass d _ hB (fun n => digitAt_lt (by omega : 0 < B) _ n)
    (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0)
    (mean_entropy_rate_of_mass d hB hκ hc0 htype) Y
    ((word_threshold_le_effective d B κ c0).trans hmass) r hr w hw
  have hnu : 1 ≤ activeNu d Y := by
    have he := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((word_threshold_le_effective d B κ c0).trans hmass))
    have hh := log_le_log (exp_pos _) he
    rw [log_exp] at hh
    exact (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans
      ((wordNuThreshold_ge_exp_one _).trans hh)
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wordRate_nonneg hnu))

/-- The genuine signed series satisfies the literal printed entropy
bound, uniformly on the full range `1 ≤ r ≤ ell/2`. -/
theorem entropy_rate_of_mass (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {κ c0 : ℝ} (hκ : 2 ≤ κ) (hc0 : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → c0*(q:ℝ)^(-κ) ≤ |logRatio a B-(p:ℝ)/q|)
    (Y : ℝ) (hmass : effectiveRateMassThreshold d B κ c0 ≤ activeMass d.P₀ Y)
    (r : ℕ) (hr : 0 < r) (hfit : 2*r ≤ optimizedWordLength d Y) :
    entropyDeficit (digitAt B (integerCoefficientSeries d.coeff B)) B r Y ≤
      effectiveRateConstant a B κ*entropyRate (activeNu d Y) := by
  have h := real_entropy_rate_of_mass d _ hB (fun n => digitAt_lt (by omega : 0 < B) _ n)
    (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0)
    (mean_entropy_rate_of_mass d hB hκ hc0 htype) Y ((le_max_right _ _).trans hmass) r hr hfit
  have hnu : 1 ≤ activeNu d Y := by
    have he := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((word_threshold_le_effective d B κ c0).trans hmass))
    have hh := log_le_log (exp_pos _) he
    rw [log_exp] at hh
    exact (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans
      ((wordNuThreshold_ge_exp_one _).trans hh)
  have hr0 : 0 ≤ entropyRate (activeNu d Y) := by
    rw [entropyRate_eq_sqrt hnu]
    exact sqrt_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)

/-- The genuine signed series satisfies the ordinary-prefix bound at
the printed `v = log(A(N)-1)`, with the same explicit coefficient. -/
theorem prefix_rate_of_mass (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B)
    {κ c0 : ℝ} (hκ : 2 ≤ κ) (hc0 : 0 < c0)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q → c0*(q:ℝ)^(-κ) ≤ |logRatio a B-(p:ℝ)/q|)
    (n : ℕ) (hmass : effectiveRateMassThreshold d B κ c0 ≤ activeMass d.P₀ n)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixWordFrequency (digitAt B (integerCoefficientSeries d.coeff B)) r n w-1/(B:ℝ)^r| ≤
      effectiveRateConstant a B κ*wordRate (prefixNu d.P₀ n)+5/sqrt n := by
  have hp := (le_max_left _ _).trans hmass
  have h := prefix_word_rate_of_mass d _ hB (fun k => digitAt_lt (by omega : 0 < B) _ k)
    (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0)
    (mean_entropy_rate_of_mass d hB hκ hc0 htype) n hp r hr w hw
  have hnu := (word_rate_prefix_comparison_of_mass d B
    (rateMeanBudgetConstant a B κ) (rateMeanMassThreshold d B κ c0) n hp).1
  have hh := mul_le_mul_of_nonneg_right (le_max_left
    (effectiveWordConstant (rateMeanBudgetConstant a B κ))
    (effectiveEntropyConstant B (rateMeanBudgetConstant a B κ)))
    (wordRate_nonneg (rateMonotonicityThreshold_ge_one.trans hnu))
  exact h.trans (add_le_add hh (le_refl (5/sqrt (n:ℝ))))

#print axioms word_rate_of_mass
#print axioms entropy_rate_of_mass
#print axioms prefix_rate_of_mass
end LambertDigits.Rates.Effective

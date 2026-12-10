import LambertDigits.Additive.ActiveArithmeticExceptions

/-! # Vanishing rates for the actual active arithmetic exceptions -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the prescribed cutoff is at most twice its defining twelfth power. -/
theorem primeCutoffLeTwicePower {w : ℕ → ℕ} {Y : ℝ} (hξ : 1 ≤ activeScale w Y) :
    (primeCutoff w Y : ℝ) ≤ 2*activeScale w Y^12 := by
  simpa only [← primeCutoffEqPaper,parameterIndexLambda] using
    LambertDigits.Arithmetic.Model.PaperParameter.P_le_two_lambda_pow
      (Y := parameterIndex w Y) (by simpa only [parameterIndexLambda] using hξ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine common saturation loss is O(ξ^-15), including every actual offset. -/
theorem smallSaturationMassEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop,
      smallSaturationMass w C' g Y ≤ 2*activeScale w Y^(-15 : ℝ) := by
  filter_upwards [sourceModulusSmall hdiv,offsetsCardBound hdiv hC' hg,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1] with Y hN hcard hξ
  have hξ0 : 0 < activeScale w Y := by linarith
  have hNtwo : 2*(modulus w Y : ℝ) ≤ sampleScale w Y := by
    have : (0 : ℝ) ≤ modulus w Y := Nat.cast_nonneg (modulus w Y)
    linarith
  calc
    _ ≤ (offsets w C' g Y).card * (primeCutoff w Y : ℝ) * activeScale w Y^(-30 : ℝ) :=
      smallSaturationMassBoundAtScale w C' g hξ0 hNtwo
    _ ≤ activeScale w Y^3 * (2*activeScale w Y^12) * activeScale w Y^(-30 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcard (primeCutoffLeTwicePower hξ) (Nat.cast_nonneg _) (by positivity))
        (Real.rpow_nonneg hξ0.le _)
    _ = 2*(activeScale w Y^3 * activeScale w Y^12 * activeScale w Y^(-30 : ℝ)) := by ring
    _ = 2*activeScale w Y^(-15 : ℝ) := by
      rw [← Real.rpow_natCast (activeScale w Y) 3,← Real.rpow_natCast (activeScale w Y) 12,
        ← Real.rpow_add hξ0,← Real.rpow_add hξ0]
      norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common actual large-square loss is O(ξ^-9), including every actual offset. -/
theorem largeSquareMassEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    ∀ᶠ Y : ℝ in atTop,
      largeSquareMass w C' g Y ≤ 6*activeScale w Y^(-9 : ℝ) := by
  filter_upwards [sourceModulusSmall hdiv,offsetsCardBound hdiv hC' hg,
    offsetsLeSample hdiv hC' hg,(activeScaleTendsto hdiv).eventually_ge_atTop 1]
    with Y hN hcard hT hξ
  have hξ0 : 0 < activeScale w Y := by linarith
  have hPlo : activeScale w Y^12 ≤ (primeCutoff w Y : ℝ) := Nat.le_ceil _
  have hP0 : (0 : ℝ) < primeCutoff w Y := lt_of_lt_of_le (pow_pos hξ0 _) hPlo
  have hPn : 0 < primeCutoff w Y := by exact_mod_cast hP0
  calc
    _ ≤ 6*(offsets w C' g Y).card/(primeCutoff w Y : ℝ) :=
      largeSquareMassBoundAtScale w C' g hPn hN hT
    _ ≤ 6*activeScale w Y^3/(primeCutoff w Y : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP0.le
    _ ≤ 6*activeScale w Y^3/(activeScale w Y^12) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hξ0 _) hPlo
    _ = 6*(activeScale w Y^3/(activeScale w Y^12)) := by ring
    _ = 6*activeScale w Y^(-9 : ℝ) := by
      rw [← Real.rpow_natCast (activeScale w Y) 3,← Real.rpow_natCast (activeScale w Y) 12,
        ← Real.rpow_sub hξ0]
      norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common literal saturation event has vanishing mass under the original AP-class source. -/
theorem smallSaturationMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (smallSaturationMass w C' g) atTop (𝓝 0) := by
  have hr := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15)).comp
    (activeScaleTendsto hdiv)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall (smallSaturationMassNonneg w C' g))
    (smallSaturationMassEventuallyBound hdiv hC' hg)
  simpa only [mul_zero,Function.comp_def] using hr

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common literal large-square event has vanishing mass under the original AP-class source. -/
theorem largeSquareMassTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g) :
    Tendsto (largeSquareMass w C' g) atTop (𝓝 0) := by
  have hr := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).comp
    (activeScaleTendsto hdiv)).const_mul 6
  apply squeeze_zero' (Eventually.of_forall (largeSquareMassNonneg w C' g))
    (largeSquareMassEventuallyBound hdiv hC' hg)
  simpa only [mul_zero,Function.comp_def] using hr

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.smallSaturationMassTendsto
#print axioms LambertDigits.Additive.Active.largeSquareMassTendsto

import LambertDigits.Additive.ActiveReadMaskLoss
import LambertDigits.Additive.ActivePhaseFieldParameters
import LambertDigits.Additive.ActiveArithmeticRates

/-! # Exact phase normalization of the active coloured read-mask loss -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual discarded read incidence mean divided by the exact target-phase cell count. -/
def readMaskLossIntensity (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (η : ℝ)
    (good : ℝ → ℕ → Prop) (Y : ℝ) : ℝ :=
  readMaskDiscardMean w Y (good Y) (phaseWordSet w η Y) (offsets w C' g Y)
    (phaseReadLength w C' g Y) / phaseFieldCellCount w C' g η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual bad-class mass is nonnegative without changing any class weights. -/
theorem readBadClassMassNonneg (w : ℕ → ℕ) (Y : ℝ) (good : ℕ → Prop) :
    0 ≤ readBadClassMass w Y good := by
  unfold readBadClassMass residueAverage
  exact div_nonneg (sum_nonneg fun a _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), both actual read-loss mechanisms are normalized by their genuine phase cells and retain the explicit factor g. -/
theorem readMaskLossIntensityEventuallyBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (good : ℝ → ℕ → Prop) :
    ∀ᶠ Y : ℝ in atTop,
      readMaskLossIntensity w C' g η good Y ≤
        (2*(g : ℝ))*readBadClassMass w Y (good Y) + (6*(g : ℝ)/η)*readDeletionRate w Y := by
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [phaseOffsetsPerCellEventually hdiv hC' hg hη hη1,
    phaseIncidencesPerCellEventually hdiv hC' hg hη hη1,
    (activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1] with Y hT hI hξ hν
  have hm : 0 < LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y) := by
    unfold LambertDigits.Arithmetic.Model.PaperParameter.m1
    rw [parameterIndexNu]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ dilation w Y → d ∣ modulus w Y := by
    intro d hd hdD
    exact smallIntegerDvdModulus hξ hν hd (by have := dilationPos w Y; nlinarith)
  have hds : phaseWordSet w η Y ⊆ fullReadDilations w Y :=
    dilations_subset_half _ hηhalf
  have hrate : 0 ≤ readDeletionRate w Y := LambertDigits.Arithmetic.Model.PaperArray.deletionRate_nonneg hm
  have hbad : 0 ≤ readBadClassMass w Y (good Y) := readBadClassMassNonneg w Y (good Y)
  have hmean := readMaskDiscardMeanLe w Y (good Y) hm hdQ
    (phaseWordSet w η Y) (offsets w C' g Y) hds (phaseReadLength w C' g Y)
  unfold readMaskLossIntensity
  calc
    _ ≤ (((phaseWordSet w η Y).card : ℝ)*phaseReadLength w C' g Y*readBadClassMass w Y (good Y) +
        ((offsets w C' g Y).card : ℝ)*readDeletionRate w Y)/phaseFieldCellCount w C' g η Y :=
      div_le_div_of_nonneg_right hmean (Nat.cast_nonneg _)
    _ = ((phaseIncidenceCount w C' g η Y : ℝ)/phaseFieldCellCount w C' g η Y)*
        readBadClassMass w Y (good Y) +
        (((offsets w C' g Y).card : ℝ)/phaseFieldCellCount w C' g η Y)*readDeletionRate w Y := by
      simp only [phaseIncidenceCount,Nat.cast_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hI hbad) (mul_le_mul_of_nonneg_right hT hrate)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), any actual good-class predicate of vanishing bad-class mass gives vanishing normalized read loss with the original class weights. -/
theorem readMaskLossIntensityTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (good : ℝ → ℕ → Prop)
    (hgood : Tendsto (fun Y : ℝ => readBadClassMass w Y (good Y)) atTop (𝓝 0)) :
    Tendsto (readMaskLossIntensity w C' g η good) atTop (𝓝 0) := by
  have hzero := (hgood.const_mul (2*(g : ℝ))).add ((readDeletionRateTendsto hdiv).const_mul (6*(g : ℝ)/η))
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    div_nonneg (readMaskDiscardMeanNonneg w Y (good Y) _ _ _) (Nat.cast_nonneg _))
    (readMaskLossIntensityEventuallyBound hdiv hC' hg hη hηhalf good)
  simpa only [mul_zero,add_zero] using hzero

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), choosing the actual saturation-good classes has exactly the already proved AP saturation mass. -/
theorem saturationReadBadClassMassEq (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) {Y : ℝ}
    (hN : 2*(modulus w Y : ℝ) ≤ sampleScale w Y) :
    readBadClassMass w Y (fun a => ¬smallSaturationFailure w C' g Y a) = smallSaturationMass w C' g Y := by
  rw [smallSaturationMass,sampleMeanEqResidueMean (modulusPos w Y) hN _
    (fun n a hna => by rw [propext (smallSaturationModEq w C' g Y hna)])]
  unfold readBadClassMass
  congr 1
  funext a
  by_cases ha : smallSaturationFailure w C' g Y a <;> simp only [ha,not_true_eq_false,not_false_eq_true,ite_true,ite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine saturation-good read mask has vanishing normalized incidence loss without an additional good-class assumption. -/
theorem saturationReadMaskLossIntensityTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (readMaskLossIntensity w C' g η (fun Y a => ¬smallSaturationFailure w C' g Y a)) atTop (𝓝 0) := by
  apply readMaskLossIntensityTendsto hdiv hC' hg hη hηhalf
  apply (smallSaturationMassTendsto hdiv hC' hg).congr'
  filter_upwards [sourceModulusSmall hdiv] with Y hN
  exact (saturationReadBadClassMassEq w C' g (by have hq0 : (0 : ℝ) ≤ modulus w Y := Nat.cast_nonneg _; linarith)).symm

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.saturationReadMaskLossIntensityTendsto

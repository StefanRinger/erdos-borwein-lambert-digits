import LambertDigits.Additive.NonlinearSourcePairMean
import LambertDigits.Additive.NonlinearArithmeticExceptionRates
import LambertDigits.Additive.NonlinearFieldNormalization

/-! # Vanishing complete pair-transfer errors for the actual nonlinear field -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the one
global coupling exception costs only the actual nonlinear read length. -/
def pairCouplingError (alpha Y : ℝ) : ℝ :=
  (readLength alpha Y : ℝ)*(arithmeticFailureMass alpha Y+4/(scale Y)^4)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
global pair-coupling and arithmetic error vanishes on every real scale. -/
theorem pairCouplingErrorTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (pairCouplingError alpha) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun Y : ℝ => 4/scale Y) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp scaleTendsto).const_mul (4 : ℝ)
  have hsum := (scaleFiveArithmeticFailureTendsto ha ha3).add hsmall
  simp only [add_zero] at hsum
  apply squeeze_zero' (by
    filter_upwards [] with Y
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (arithmeticFailureMassNonneg alpha Y) (by positivity))) ?_ hsum
  filter_upwards [offsetsCardBound ha ha3,scaleTendsto.eventually_ge_atTop 1]
    with Y hT hlam
  have hlam0 : 0<scale Y := by linarith
  have hL : (readLength alpha Y : ℝ)≤(scale Y)^3 := by
    have hD := PaperParameter.D_pos Y
    have hlen : readLength alpha Y≤(offsets alpha Y).card := by rw [offsetsCard]; nlinarith
    exact (Nat.cast_le.mpr hlen).trans hT
  have hL5 : (readLength alpha Y : ℝ)≤(scale Y)^5 :=
    hL.trans (pow_le_pow_right₀ hlam (by decide))
  unfold pairCouplingError
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hL5 (arithmeticFailureMassNonneg alpha Y)
  · refine (mul_le_mul_of_nonneg_right hL (by positivity : 0≤4/(scale Y)^4)).trans_eq ?_
    field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), this exact
majorant retains the original moving source collision mean and both real
source and coupling error terms. -/
def pairMajorant (alpha η Y : ℝ) : ℝ :=
  2*(1+4*PaperParameter.Q Y/PaperParameter.N Y)*
    (dilationCollisionMean (powerOmegaShift alpha) η Y+collisionBoundaryMean alpha η Y)+
      pairCouplingError alpha Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the complete
actual pair majorant tends to one, using the fully proved original source law. -/
theorem pairMajorantTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (pairMajorant alpha η) atTop (𝓝 1) := by
  have ha0 : 0<alpha := by linarith
  have hq : Tendsto (fun Y => 4*(PaperParameter.Q Y : ℝ)/PaperParameter.N Y) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using PaperParameter.Q_div_N_tendsto.const_mul (4 : ℝ)
  have h := (((hq.const_add 1).const_mul 2).mul
    ((powerDilationCollisionMeanTendsto hAS ha ha3 hη hηhalf).add
      (collisionBoundaryMeanTendsto ha0 ha3 hη hηhalf))).add (pairCouplingErrorTendsto ha0 ha3)
  norm_num only [add_zero,mul_one,zero_add,mul_zero,mul_inv_cancel₀
    (by norm_num : (2 : ℝ)≠0)] at h
  exact h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
cell-normalized pair majorant also tends to one with the exact read/interior ratio. -/
theorem normalizedPairMajorantTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    Tendsto (fun Y => pairMajorant alpha η Y*
      ((incidenceCount alpha η Y : ℝ)/cellCount alpha η Y)) atTop (𝓝 1) := by
  simpa only [mul_one] using (pairMajorantTendsto hAS ha ha3 hη hηhalf).mul
    (incidenceRatioTendsto (by linarith) ha3 hη (by linarith))

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.pairMajorantTendsto

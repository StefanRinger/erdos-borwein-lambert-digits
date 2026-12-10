import LambertDigits.Additive.NonlinearReadLoss
import LambertDigits.Additive.NonlinearClassExceptionRates

/-! # All actual nonlinear read losses vanish at the original normalization -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both actual
read-loss mechanisms retain their exact original incidence/cell factors. -/
theorem readDiscardIntensityEventuallyBound {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    ∀ᶠ Y : ℝ in atTop, readDiscardIntensity alpha η Y ≤
      2*classFailureMass alpha Y+(6/η)*PaperArray.deletionRate Y := by
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [scaleTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    marginLtWordLengthEventually ha ha3,readLengthLeTwiceInteriorEventually ha ha3,
    (incidenceRatioTendsto ha ha3 hη hη1).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ)<2))]
    with Y hlam hnu hx hL hI
  have hm : 0 < m1 Y := Real.rpow_pos_of_pos (by linarith : 0 < nu Y) _
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d∣Q Y :=
    fun d hd hD => dilationDividesModulus hlam hnu hd hD
  have hb := readDiscardMeanLe (alpha := alpha) hηhalf hm hdQ
  have hr := PaperArray.deletionRate_nonneg hm
  have hc := classFailureMassNonneg alpha Y
  have ht := offsetsPerCellLe hη hη1 hx hL
  unfold readDiscardIntensity
  calc
    _ ≤ ((incidenceCount alpha η Y : ℝ)*classFailureMass alpha Y+
        ((offsets alpha Y).card : ℝ)*PaperArray.deletionRate Y)/cellCount alpha η Y :=
      div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
    _ = ((incidenceCount alpha η Y : ℝ)/cellCount alpha η Y)*classFailureMass alpha Y+
        (((offsets alpha Y).card : ℝ)/cellCount alpha η Y)*PaperArray.deletionRate Y := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hI hc) (mul_le_mul_of_nonneg_right ht hr)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
full read-mask loss tends to zero with unchanged initial weights and cells. -/
theorem readDiscardIntensityTendsto {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    Tendsto (readDiscardIntensity alpha η) atTop (𝓝 0) := by
  have h := ((classFailureMassTendsto ha ha3).const_mul 2).add
    (PaperArray.deletionRate_tendsto.const_mul (6/η))
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    div_nonneg (readDiscardMeanNonneg alpha η Y) (Nat.cast_nonneg _))
    (readDiscardIntensityEventuallyBound ha ha3 hη hηhalf)
  simpa only [mul_zero,add_zero] using h

end LambertDigits.Additive.Nonlinear

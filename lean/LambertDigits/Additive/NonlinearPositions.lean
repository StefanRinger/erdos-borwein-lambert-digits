import LambertDigits.Additive.NonlinearCollisionBoundary
import LambertDigits.Additive.WordPositions

/-! # Actual nonlinear words on the original dyadic output scale -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
nonlinear word length is negligible at every real output scale. -/
theorem wordLengthOverOutputTendsto {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (fun Y : ℝ => (wordLength alpha Y : ℝ)/Y) atTop (𝓝 0) := by
  apply squeeze_zero' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY) ?_ (readLengthOverSqrtTendsto ha ha3)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hs : 0 < sqrt Y := sqrt_pos.mpr (by linarith)
  have hsq : sqrt Y ≤ Y := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  calc
    _ ≤ (wordLength alpha Y : ℝ)/sqrt Y :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs hsq
    _ ≤ ((readLength alpha Y+1 : ℕ) : ℝ)/sqrt Y :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast (show wordLength alpha Y ≤ readLength alpha Y+1 by
          unfold readLength; omega)) hs.le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the real
AP, endpoint and word-position errors vanish on the unchanged output scale. -/
def outputPositionError (alpha Y : ℝ) : ℝ :=
  3/Y+4*((Q Y : ℝ)+D Y)/N Y+2*(wordLength alpha Y : ℝ)/Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
literal nonlinear output-position error tends to zero. -/
theorem outputPositionErrorTendsto {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (outputPositionError alpha) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y : ℝ => 3/Y) atTop (𝓝 0) := tendsto_id.const_div_atTop 3
  have h := (hi.add position_error_tendsto).add
    ((wordLengthOverOutputTendsto ha ha3).const_mul 2)
  change Tendsto (fun Y => 3/Y+4*((Q Y : ℝ)+D Y)/N Y+2*(wordLength alpha Y : ℝ)/Y)
    atTop (𝓝 0)
  simpa only [zero_add,mul_zero,mul_div_assoc] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the real
restricted nonlinear word mean for a bounded actual output test. -/
def outputWordMean (alpha η Y : ℝ) (test : ℕ → ℝ) : ℝ :=
  sampleRestrictedWordMean test (D Y) (Q Y) (margin alpha Y) (wordLength alpha Y) η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
original AP word mean is controlled by the true dyadic output test,
uniformly over every bounded test and every retained dilation width. -/
theorem outputWordMeanUpperEventually {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,∀η : ℝ,0 < η → η ≤ 1 → ∀test : ℕ → ℝ,
      (∀n,0 ≤ test n) → (∀n,test n ≤ 1) →
      outputWordMean alpha η Y test ≤ dyadicMean test Y+4*η+ε := by
  filter_upwards [marginLtWordLengthEventually ha ha3,eventually_gt_atTop (0 : ℝ),
    (outputPositionErrorTendsto ha ha3).eventually (ge_mem_nhds hε)]
    with Y hx hY herr η hη hη1 test ht0 ht1
  have h := sampleRestrictedWordUpperDyadic test ht0 ht1 (D_pos Y) (Q_pos Y) hY hη hη1 hx
  change outputWordMean alpha η Y test ≤ _ at h
  have herror : 3/Y+(4*((Q Y : ℝ)+D Y)/((D Y : ℝ)*Y)+
      2*(wordLength alpha Y : ℝ)/Y) ≤ ε := by
    simpa only [outputPositionError,N,add_assoc] using herr
  linarith

end LambertDigits.Additive.Nonlinear

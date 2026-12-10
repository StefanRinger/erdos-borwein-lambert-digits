import LambertDigits.Normality.Divergence.ExponentialParameters

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Normality.Divergence.MStarDataDiv

variable {a : ℕ}

/-- Paper: par:orders, logarithmic upper bound for
    the active scale at every sufficiently large natural output scale.
-/
theorem eventually_activeScale_nat_le_loglog (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      d.activeScale (Y : ℝ) ≤
        2 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    d.eventually_activeScale_le_two_log_log

/-- Paper: par:orders, the actual multiplicative
    word length has a quadratic logarithmic upper bound.
-/
theorem eventually_wordLengthNat_loglog_bound (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      (d.wordLengthNat Y : ℝ) ≤
        4 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ) := by
  filter_upwards [d.eventually_activeScale_nat_le_loglog] with Y hA
  have hL : (d.wordLengthNat Y : ℝ) ≤
      d.activeScale (Y : ℝ) ^ (2 : ℕ) := Nat.floor_le (sq_nonneg _)
  have hSquare := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hA 2
  nlinarith

/-- Paper: par:orders, retained word length divided
    by the actual output scale tends to zero.
-/
theorem wordLengthNat_div_scale_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y : ℕ => (d.wordLengthNat Y : ℝ) / (Y : ℝ))
      atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    LambertDigits.Digits.Foundation.EntropyTransfer.nat_loglog_polynomial_div_rpow_tendsto_zero
      d.wordLengthNat (by norm_num : (0 : ℝ) ≤ 4) 2
      (by norm_num : (0 : ℝ) < 1)
      d.eventually_wordLengthNat_loglog_bound

/-- Paper: par:orders, an elementary exponential
    upper bound for the actual CRT modulus.
-/
theorem eventually_modulusNat_exp_loglog_bound (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      (d.modulusNat Y : ℝ) ≤
        Real.exp (8 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ)) := by
  have hDlim : Tendsto d.dilationNat atTop atTop :=
    d.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop
  have hDScale : ∀ᶠ Y : ℕ in atTop,
      (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      d.eventually_activeDilation_le_scale
  filter_upwards [hDlim.eventually_ge_atTop 2, hDScale,
    d.eventually_activeScale_nat_le_loglog] with Y hD hDScaleY hA
  have hLog := LambertDigits.Digits.Foundation.EntropyTransfer.log_dilationCRTModulus_le hD
  have hDUpper : (d.dilationNat Y : ℝ) ≤
      2 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y := hDScaleY.trans hA
  have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (d.dilationNat Y)) hDUpper 2
  have hQpos : (0 : ℝ) < d.modulusNat Y :=
    Nat.cast_pos.mpr (d.modulusNat_pos Y)
  change Real.log (d.modulusNat Y : ℝ) ≤ 2 * (d.dilationNat Y : ℝ) ^ 2 at hLog
  rw [← Real.exp_log hQpos]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Paper: par:orders, the actual CRT modulus is
    negligible relative to the actual sample size D(Y) times Y.
-/
theorem modulusNat_div_sampleSize_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y : ℕ =>
      (d.modulusNat Y : ℝ) / ((d.dilationNat Y * Y : ℕ) : ℝ))
      atTop (𝓝 0) := by
  exact LambertDigits.Digits.Foundation.EntropyTransfer.exp_loglog_polynomial_modulus_ratio_tendsto_zero
    d.dilationNat d.modulusNat 8 2
    (Eventually.of_forall (fun Y => Nat.succ_le_of_lt (d.dilationNat_pos Y)))
    d.eventually_modulusNat_exp_loglog_bound

end LambertDigits.Normality.Divergence.MStarDataDiv

namespace LambertDigits.Normality.Divergence.MStarDataDiv

variable {a : ℕ}

/-- Paper: par:orders, the actual CRT modulus is
    bounded by every positive power of the actual output scale.
-/
theorem eventually_modulusNat_le_scale_rpow (d : MStarDataDiv a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, (d.modulusNat Y : ℝ) ≤ (Y : ℝ) ^ ε := by
  have hSmall : Tendsto (fun Y : ℕ =>
      8 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ) / Real.log (Y : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog_pow_div_log_tendsto_zero 2).const_mul
        (8 : ℝ)
  have hLogNat : Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [d.eventually_modulusNat_exp_loglog_bound,
    hSmall.eventually_le_const hε, hLogNat.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with Y hQ hSmallY hLog hY
  have hY0 : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hExp : 8 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ) ≤
      ε * Real.log (Y : ℝ) := (div_le_iff₀ hLog).mp hSmallY
  calc
    (d.modulusNat Y : ℝ) ≤
        Real.exp (8 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ)) := hQ
    _ ≤ Real.exp (Real.log (Y : ℝ) * ε) :=
      Real.exp_le_exp.mpr (by simpa only [mul_comm] using hExp)
    _ = (Y : ℝ) ^ ε := (Real.rpow_def_of_pos hY0 ε).symm

/-- Paper: par:orders, every positive subpower of the
    true integer sample bounds the actual CRT modulus eventually.
-/
theorem eventually_modulusNat_le_sampleSize_rpow (d : MStarDataDiv a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop,
      (d.modulusNat Y : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) ^ ε := by
  filter_upwards [d.eventually_modulusNat_le_scale_rpow ε hε] with Y hQ
  have hYN : (Y : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) := by
    rw [activeSampleSizeNat_cast]
    exact LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) (Nat.cast_nonneg Y)
  exact hQ.trans (Real.rpow_le_rpow (Nat.cast_nonneg Y) hYN hε.le)

/-- Paper: par:orders, the literal retained word plus
    the literal ceiling padding has quadratic active-scale size.
-/
theorem eventually_truncationLengthNat_sq_bound (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      (d.truncationLengthNat B Y : ℝ) + 1 ≤
        2 * d.activeScale (Y : ℝ) ^ (2 : ℕ) := by
  let C : ℝ := 4 / (d.tailExponent * Real.log (B : ℝ))
  have hLogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hC : 0 < C := div_pos (by norm_num) (mul_pos d.tailExponent_pos hLogB)
  have hALim : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hALim.eventually_ge_atTop (C + 2), hALim.eventually_ge_atTop 1]
    with Y hA hA1
  have hL : (d.wordLengthNat Y : ℝ) ≤
      d.activeScale (Y : ℝ) ^ (2 : ℕ) := Nat.floor_le (sq_nonneg _)
  have hArg : 4 * d.activeScale (Y : ℝ) /
      (d.tailExponent * Real.log (B : ℝ)) = C * d.activeScale (Y : ℝ) := by
    dsimp only [C]
    ring
  have hH : (d.tailPaddingNat B Y : ℝ) < C * d.activeScale (Y : ℝ) + 1 := by
    change (⌈4 * d.activeScale (Y : ℝ) /
      (d.tailExponent * Real.log (B : ℝ))⌉₊ : ℝ) < _
    rw [hArg]
    exact Nat.ceil_lt_add_one (mul_nonneg hC.le (d.activeScale_pos (Y : ℝ)).le)
  simp only [truncationLengthNat, Nat.cast_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (d.activeScale_pos (Y : ℝ)).le]

/-- Paper: par:orders, the actual truncation length
    has quadratic logarithmic size.
-/
theorem eventually_truncationLengthNat_loglog_bound (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      (d.truncationLengthNat B Y : ℝ) ≤
        8 * LambertDigits.Digits.Foundation.EntropyTransfer.profileTailLogLog Y ^ (2 : ℕ) := by
  filter_upwards [d.eventually_truncationLengthNat_sq_bound hB,
    d.eventually_activeScale_nat_le_loglog] with Y hJ hA
  have hSquare := pow_le_pow_left₀ (d.activeScale_pos (Y : ℝ)).le hA 2
  nlinarith

/-- Paper: par:orders, the actual truncation length
    is negligible relative to the actual output scale.
-/
theorem truncationLengthNat_div_scale_tendsto_zero (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℕ => (d.truncationLengthNat B Y : ℝ) / (Y : ℝ))
      atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    LambertDigits.Digits.Foundation.EntropyTransfer.nat_loglog_polynomial_div_rpow_tendsto_zero
      (d.truncationLengthNat B) (by norm_num : (0 : ℝ) ≤ 8) 2
      (by norm_num : (0 : ℝ) < 1)
      (d.eventually_truncationLengthNat_loglog_bound hB)

/-- Paper: par:orders, every prime of the actual
    active window exceeds the actual dilation cutoff.
-/
theorem eventually_activeWindowPrimes_gt_dilation (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ d.activeWindowPrimes (Y : ℝ),
      d.dilationNat Y < p := by
  have hDScale : ∀ᶠ Y : ℕ in atTop,
      (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      d.eventually_activeDilation_le_scale
  filter_upwards [hDScale] with Y hD
  intro p hp
  have hLower := ((d.mem_activeWindowPrimes_nat Y p).mp hp).2.2.1
  have hOne : 1 ≤ d.activeScale (Y : ℝ) :=
    le_trans (by norm_num) (d.activeScale_ge_two (Y : ℝ))
  have hPow : d.activeScale (Y : ℝ) ≤ d.activeScale (Y : ℝ) ^ (12 : ℕ) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hOne (by decide : (1 : ℕ) ≤ 12))
  exact_mod_cast lt_of_le_of_lt (hD.trans hPow) hLower

end LambertDigits.Normality.Divergence.MStarDataDiv

namespace LambertDigits.Normality.Divergence.MStarDataDiv

variable {a : ℕ}

/-- Paper: lem:tail (Lemma F.5), the actual truncation fits inside
    half of the actual integer source sample eventually. -/
theorem eventually_two_truncationLengthNat_le_sampleSize
    (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      2 * d.truncationLengthNat B Y ≤ d.activeSampleSizeNat Y := by
  filter_upwards [
    (d.truncationLengthNat_div_scale_tendsto_zero hB).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℕ)] with Y hRatio hY
  have hY0 : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hJReal := (div_le_iff₀ hY0).mp hRatio
  have hJNat : 2 * d.truncationLengthNat B Y ≤ Y := by
    exact_mod_cast (show (2 : ℝ) * (d.truncationLengthNat B Y : ℝ) ≤
      (Y : ℝ) by linarith)
  have hYN : Y ≤ d.activeSampleSizeNat Y := by
    change Y ≤ d.dilationNat Y * Y
    calc
      Y = 1 * Y := by omega
      _ ≤ d.dilationNat Y * Y :=
        Nat.mul_le_mul_right Y (Nat.succ_le_of_lt (d.dilationNat_pos Y))
  exact hJNat.trans hYN

/-- Paper: lem:tail (Lemma F.5), the literal ceiling padding gives
    the exponential Markov threshold on every output scale. -/
theorem exp_activeScale_le_tailPadding_power
    (d : MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) (Y : ℕ) :
    Real.exp (4 * d.activeScale (Y : ℝ)) ≤
      ((B : ℝ) ^ d.tailPaddingNat B Y) ^ d.tailExponent := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := lt_trans zero_lt_one hB1
  have hDen : 0 < d.tailExponent * Real.log (B : ℝ) :=
    mul_pos d.tailExponent_pos (Real.log_pos hB1)
  have hCeil : 4 * d.activeScale (Y : ℝ) /
      (d.tailExponent * Real.log (B : ℝ)) ≤ (d.tailPaddingNat B Y : ℝ) :=
    Nat.le_ceil _
  have hBound := (div_le_iff₀ hDen).mp hCeil
  rw [Real.rpow_def_of_pos (pow_pos hB0 _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  calc
    4 * d.activeScale (Y : ℝ) ≤
        (d.tailPaddingNat B Y : ℝ) * (d.tailExponent * Real.log (B : ℝ)) := hBound
    _ = ((d.tailPaddingNat B Y : ℝ) * Real.log (B : ℝ)) * d.tailExponent := by ring

end LambertDigits.Normality.Divergence.MStarDataDiv

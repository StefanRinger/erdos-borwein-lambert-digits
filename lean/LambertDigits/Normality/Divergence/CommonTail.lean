import LambertDigits.Normality.Divergence.CommonTailProbability
import LambertDigits.Normality.Divergence.ActiveScaleComparison
import LambertDigits.Normality.Divergence.TailAsymptotics
import LambertDigits.Normality.Divergence.Assumptions

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), the actual common signed-tail
    probability on the actual arithmetic-class source tends to zero. -/
theorem activeCommonTailInput : ActiveCommonTailInput := by
  intro a B d hB g hg
  obtain ⟨C, T, hC, hT, hbound⟩ := activeResidueCommonTailBound d hB hg
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := lt_trans zero_lt_one hBr
  let c : ℝ := Real.exp ((Real.log 2 + 1) / 2)
  have hc : 0 < c := Real.exp_pos _
  have hK : Tendsto (fun Y : ℕ => 2 * d.activeSampleSizeNat Y) atTop atTop :=
    tendsto_atTop_mono (fun Y => by omega) d.activeSampleSizeNat_tendsto
  have hError : Tendsto
      (fun Y : ℕ => fractionalForwardError (B : ℝ) d.tailExponent T
        (2 * d.activeSampleSizeNat Y)) atTop (𝓝 0) :=
    (fractionalForwardError_tendsto_zero hBr d.tailExponent_pos T).comp hK
  have hD : ∀ᶠ Y : ℕ in atTop,
      (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually d.eventually_activeDilation_le_scale
  apply squeeze_zero' ?_ ?_ (d.activeExponentialAbsorption (C * c))
  · exact Eventually.of_forall (fun Y => by
      unfold averageAPBadProbability LambertDigits.Digits.Foundation.Resonant.apMean
      positivity)
  · filter_upwards [d.eventually_two_modulusNat_le_sampleSize,
      d.eventually_two_truncationLengthNat_le_sampleSize hB, hD,
      d.eventually_exp_activeScale_dilated_nat_le 4 (by norm_num),
      hError.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
      with Y hQ hJ hD hMass hError
    have hActual := hbound (d.modulusNat_pos Y) hQ (d.dilationNat Y)
      (d.wordLengthNat Y) (d.tailPaddingNat B Y)
      (show d.wordLengthNat Y + d.tailPaddingNat B Y ≤ d.activeSampleSizeNat Y by
        change d.truncationLengthNat B Y ≤ d.activeSampleSizeNat Y
        omega)
    have hNumerator :
        C * (d.dilationNat Y : ℝ) ^ 2 *
            Real.exp (activeMass d.P₀ (4 * (d.activeSampleSizeNat Y : ℝ)) / 2) +
          (d.dilationNat Y : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent T
            (2 * d.activeSampleSizeNat Y) ≤
        (C * c) * d.activeScale (Y : ℝ) ^ 2 *
          Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ) := by
      apply add_le_add
      · have hCD : C * (d.dilationNat Y : ℝ) ^ 2 ≤
            C * d.activeScale (Y : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) hC.le
        calc
          _ ≤ (C * d.activeScale (Y : ℝ) ^ 2) *
              (c * Real.exp (d.activeScale (Y : ℝ) / 2)) :=
            mul_le_mul hCD hMass (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      · calc
          _ ≤ (d.dilationNat Y : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hError (Nat.cast_nonneg _)
          _ ≤ d.activeScale (Y : ℝ) := by simpa using hD
    have hU0 : 0 ≤ (C * c) * d.activeScale (Y : ℝ) ^ 2 *
        Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ) := by
      have := d.activeScale_pos (Y : ℝ)
      positivity
    calc
      _ ≤ (C * (d.dilationNat Y : ℝ) ^ 2 *
            Real.exp (activeMass d.P₀ (4 * (d.activeSampleSizeNat Y : ℝ)) / 2) +
          (d.dilationNat Y : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent T
            (2 * d.activeSampleSizeNat Y)) /
          ((B : ℝ) ^ d.tailPaddingNat B Y) ^ d.tailExponent := by
        change averageAPBadProbability
          (fun (_r n : ℕ) => ∃ e : ↥(Ioc (d.dilationNat Y / 2) (d.dilationNat Y)),
            1 / (B : ℝ) ^ d.wordLengthNat Y ≤
              |signedSeriesFarTail g B (ceilIndex e n)
                (d.wordLengthNat Y + d.tailPaddingNat B Y)|)
          (d.activeSampleSizeNat Y) (d.modulusNat Y) ≤ _
        exact hActual
      _ ≤ ((C * c) * d.activeScale (Y : ℝ) ^ 2 *
          Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ)) /
          ((B : ℝ) ^ d.tailPaddingNat B Y) ^ d.tailExponent :=
        div_le_div_of_nonneg_right hNumerator
          (Real.rpow_nonneg (pow_nonneg hB0.le _) _)
      _ ≤ ((C * c) * d.activeScale (Y : ℝ) ^ 2 *
          Real.exp (d.activeScale (Y : ℝ) / 2) + d.activeScale (Y : ℝ)) /
          Real.exp (4 * d.activeScale (Y : ℝ)) :=
        div_le_div_of_nonneg_left hU0 (Real.exp_pos _)
          (d.exp_activeScale_le_tailPadding_power hB Y)
      _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeCommonTailInput
#print axioms LambertDigits.Normality.Divergence.activeCommonTailInput
#print LambertDigits.Normality.Divergence.ActiveCommonTailInput

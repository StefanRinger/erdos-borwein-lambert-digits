import LambertDigits.Normality.Divergence.Exponential.BoundaryScales
import LambertDigits.Normality.Divergence.Exponential.ReadDensity
import LambertDigits.Normality.Divergence.Exponential.OutsideWindow

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.RemainderLimit
open APMoments BoundaryScales ReadDensity
variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:Frest (Lemma F.3), the literal V/Q remainder entropy vanishes. -/
theorem readDensity_outside_entropy_tendsto_zero :
    Tendsto (fun Y => (readDensity d) Y *
      (log (outsideMomentBound (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y) + 1) + 1))
      atTop (𝓝 0) := by
  have hlim := ((readDensity_tendsto_zero d).mul_const (log 22 + 1)).add
    (readDensity_mul_log_nu_tendsto_zero d)
  simp only [zero_mul, zero_add] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun Y => by
      have hp := outsideMomentBound_pos (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y)
      exact mul_nonneg ((readDensity_nonneg d) Y)
        (add_nonneg (log_nonneg (by linarith)) zero_le_one)
  · filter_upwards [OutsideWindow.outsideMoment_le_eventually d, (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with Y hb hn
    simp only [Function.comp_apply] at hn
    have hp := outsideMomentBound_pos (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y)
    have hlog : log (outsideMomentBound (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y) + 1) ≤
        log 22 + log (d.activeNu (Y : ℝ)) := by
      have hh := log_le_log (by linarith : 0 < outsideMomentBound (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ))
        (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y) + 1) (show outsideMomentBound (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ))
        (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y) + 1 ≤ 22 * d.activeNu (Y : ℝ) by linarith)
      rw [log_mul (by norm_num) (by linarith : d.activeNu (Y : ℝ) ≠ 0)] at hh
      exact hh
    calc
      _ ≤ (readDensity d) Y * ((log 22 + log (d.activeNu (Y : ℝ))) + 1) :=
        mul_le_mul_of_nonneg_left (show _ + 1 ≤ _ + 1 by linarith [hlog]) ((readDensity_nonneg d) Y)
      _ = (readDensity d) Y * (log 22 + 1) + (readDensity d) Y * log (d.activeNu (Y : ℝ)) := by ring

/-- Paper: lem:Frest (Lemma F.3), the literal V/Q remainder entropy vanishes. -/
theorem readDensity_largeRecord_entropy_tendsto_zero  :
    Tendsto (fun Y => (readDensity d) Y *
      largeRecordEntropyBudget d (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y) (3*d.activeSampleSizeNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ))) atTop (𝓝 0) := by
  have hQ := natMeanEntropyBound_tendsto_zero (repeatedMoment_tendsto_zero d)
  have hG := (repeatedMoment_tendsto_zero d).mul_const (log (8*d.majorantBase^2 : ℕ))
  have hsmall := (readDensity_tendsto_zero d).mul (hQ.add hG)
  have hh := (readDensity_outside_entropy_tendsto_zero d).add hsmall
  simpa only [largeRecordEntropyBudget, mul_add, add_zero, zero_mul, zero_add] using hh

def restEntropyTerms  (Y : ℕ) : ℝ :=
  (readDensity d) Y * largeRecordEntropyBudget d (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y) (3*d.activeSampleSizeNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) +
    (((smallPrimeWindow (d.dilationNat Y)).card : ℝ)/(d.dilationNat Y : ℝ)) *
      natMeanEntropyBound (smallResidualMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y))

/-- Paper: lem:Frest (Lemma F.3), the complete literal V/Q/Ecap entropy budget. -/
theorem restEntropyTerms_nonneg  (Y : ℕ) :
    0 ≤ restEntropyTerms d Y := by
  have hQ : 0 < repeatedMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y) (3*d.activeSampleSizeNat Y) := by
    have hd : (0 : ℝ) < d.dilationNat Y := Nat.cast_pos.mpr (d.dilationNat_pos Y)
    unfold repeatedMomentBound
    positivity
  have hV := outsideMomentBound_pos (d.dilationNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y)
  have hsmall := natMeanEntropyBound_nonneg (smallResidualMomentBound_pos (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y))
  have hG : 0 ≤ log (8*d.majorantBase^2 : ℕ) := by
    apply log_nonneg
    have hk : 1 ≤ d.majorantBase := by have := d.two_le_majorantBase; omega
    exact_mod_cast (show 1 ≤ 8*d.majorantBase^2 by nlinarith [one_le_pow₀ hk (n := 2)])
  have hlarge : 0 ≤ largeRecordEntropyBudget d (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y) (3*d.activeSampleSizeNat Y) (⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊) (d.activeWindowUpper (Y : ℝ)) := by
    unfold largeRecordEntropyBudget
    exact add_nonneg (add_nonneg (log_nonneg (by linarith)) zero_le_one)
      (add_nonneg (natMeanEntropyBound_nonneg hQ) (mul_nonneg hQ.le hG))
  exact add_nonneg (mul_nonneg ((readDensity_nonneg d) Y) hlarge) (mul_nonneg (by positivity) hsmall)

/-- Paper: lem:Frest (Lemma F.3), the complete literal V/Q/Ecap entropy budget. -/
theorem restEntropyTerms_tendsto_zero  :
    Tendsto (restEntropyTerms d) atTop (𝓝 0) := by
  change Tendsto (fun Y => restEntropyTerms d Y) atTop (𝓝 0)
  simpa only [restEntropyTerms, zero_add] using
    (readDensity_largeRecord_entropy_tendsto_zero d).add (small_prime_entropy_tendsto_zero d)

#print axioms restEntropyTerms_tendsto_zero
end LambertDigits.Normality.Divergence.Exponential.RemainderLimit

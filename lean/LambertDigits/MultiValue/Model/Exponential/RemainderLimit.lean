import LambertDigits.MultiValue.Model.Exponential.APRemainderBudget
import LambertDigits.MultiValue.Model.Parameters
import LambertDigits.Normality.Divergence.Exponential.RemainderLimit

/-! # Vanishing entropy of the complete multivalue remainder

the finite number of outside coordinates multiplies
the existing vanishing outside cost by rank. The enlarged repeated-label
alphabet changes only a fixed logarithmic constant. The cap cost and the
sparse read density are exactly those already proved for the active union.
-/

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.RemainderLimit
open APMoments
open LambertDigits.Normality.Divergence.Exponential.APMoments
  (outsideMomentBound outsideMomentBound_pos smallResidualMomentBound
   smallResidualMomentBound_pos natMeanEntropyBound_nonneg)
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- the exact density of the common divisor read mask.
-/
abbrev readDensity (Y : ℕ) : ℝ :=
  LambertDigits.Normality.Divergence.Exponential.ReadDensity.readDensity d.majorantModel Y

/-- the exact outside-vector and repeated-record
costs tend to zero after multiplication by the sparse read density.
-/
theorem readDensity_largeRecord_entropy_tendsto_zero :
    Tendsto (fun Y => readDensity d Y * largeRecordEntropyBudget d
      (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y)
      (3 * d.activeSampleSizeNat Y) ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
      (d.activeWindowUpper (Y : ℝ))) atTop (𝓝 0) := by
  have hr := LambertDigits.Normality.Divergence.Exponential.BoundaryScales.repeatedMoment_tendsto_zero
    d.majorantModel
  have hQ := natMeanEntropyBound_tendsto_zero hr
  have hG := hr.mul_const (log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ))
  have hsmall := (LambertDigits.Normality.Divergence.Exponential.ReadDensity.readDensity_tendsto_zero
    d.majorantModel).mul (hQ.add hG)
  have hout := (LambertDigits.Normality.Divergence.Exponential.RemainderLimit.readDensity_outside_entropy_tendsto_zero
    d.majorantModel).const_mul (rank : ℝ)
  have h := hout.add hsmall
  convert h using 1
  · funext Y
    rw [show d.majorantModel.activeScale = d.activeScale from rfl]
    simp only [largeRecordEntropyBudget, repeatedMomentBound,
      LambertDigits.Normality.Divergence.Exponential.APMoments.repeatedMomentBound]
    change _ = (rank : ℝ) * (readDensity d Y * _) + readDensity d Y * _
    ring
  · simp

/-- the complete unnormalized per-offset budget.
-/
def restEntropyTerms (Y : ℕ) : ℝ :=
  readDensity d Y * largeRecordEntropyBudget d
    (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y)
    (3 * d.activeSampleSizeNat Y) ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
    (d.activeWindowUpper (Y : ℝ)) +
  (((smallPrimeWindow (d.dilationNat Y)).card : ℝ) / d.dilationNat Y) *
    natMeanEntropyBound (smallResidualMomentBound (d.activeSampleSizeNat Y)
      (d.modulusNat Y) (3 * d.activeSampleSizeNat Y))

/-- every term in the genuine entropy budget is nonnegative.
-/
theorem restEntropyTerms_nonneg (Y : ℕ) : 0 ≤ restEntropyTerms d Y := by
  have hQ : 0 < repeatedMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y)
      (d.dilationNat Y) (3 * d.activeSampleSizeNat Y) := by
    have hd : (0 : ℝ) < d.dilationNat Y := Nat.cast_pos.mpr (d.dilationNat_pos Y)
    unfold repeatedMomentBound
    positivity
  have hV := outsideMomentBound_pos (d.dilationNat Y)
    ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊ (d.activeWindowUpper (Y : ℝ))
    (d.activeSampleSizeNat Y) (d.modulusNat Y) (3 * d.activeSampleSizeNat Y)
  have hsmall := natMeanEntropyBound_nonneg (smallResidualMomentBound_pos
    (d.activeSampleSizeNat Y) (d.modulusNat Y) (3 * d.activeSampleSizeNat Y))
  have hG : 0 ≤ log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
    apply log_nonneg
    have hk : 1 ≤ d.majorantBase := by have := d.two_le_majorantBase; omega
    exact_mod_cast (show 1 ≤ 4 * (rank + 1) * d.majorantBase ^ 2 by
      have hp := one_le_pow₀ hk (n := 2)
      nlinarith)
  have hlarge : 0 ≤ largeRecordEntropyBudget d (d.activeSampleSizeNat Y)
      (d.modulusNat Y) (d.dilationNat Y) (3 * d.activeSampleSizeNat Y)
      ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊ (d.activeWindowUpper (Y : ℝ)) := by
    unfold largeRecordEntropyBudget
    exact add_nonneg
      (mul_nonneg (Nat.cast_nonneg rank) (add_nonneg (log_nonneg (by linarith)) zero_le_one))
      (add_nonneg (natMeanEntropyBound_nonneg hQ) (mul_nonneg hQ.le hG))
  exact add_nonneg
    (mul_nonneg (LambertDigits.Normality.Divergence.Exponential.ReadDensity.readDensity_nonneg d.majorantModel Y) hlarge)
    (mul_nonneg (by positivity) hsmall)

/-- the literal outside, repeated and capped record
has a vanishing per-offset budget.
-/
theorem restEntropyTerms_tendsto_zero :
    Tendsto (restEntropyTerms d) atTop (𝓝 0) := by
  change Tendsto (fun Y => restEntropyTerms d Y) atTop (𝓝 0)
  simpa only [restEntropyTerms, zero_add] using
    (readDensity_largeRecord_entropy_tendsto_zero d).add
      (LambertDigits.Normality.Divergence.Exponential.BoundaryScales.small_prime_entropy_tendsto_zero d.majorantModel)

end LambertDigits.MultiValue.Model.Exponential.RemainderLimit

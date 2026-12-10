import LambertDigits.MultiValue.Model.Moments
import LambertDigits.Normality.Divergence.ExponentialGeometry

/-!
# Literal common scales for several active values

All geometric parameters depend only on the union of active prime
classes and on the local growth base. The positive majorant preserves
these data exactly, so the existing scale and CRT estimates apply without
changing any prime interval, word length, or sample size.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- the total active mass at the output scale.
-/
abbrev activeScale (Y : ℝ) : ℝ := d.activeMass Y

/-- the logarithm of the total active mass.
-/
abbrev activeNu (Y : ℝ) : ℝ := d.majorantModel.activeNu Y

/-- the actual integer dilation cutoff.
-/
abbrev activeDilation (Y : ℝ) : ℕ := d.majorantModel.activeDilation Y

/-- the actual real sample size.
-/
abbrev activeSampleSize (Y : ℝ) : ℝ := d.majorantModel.activeSampleSize Y

/-- the open lower boundary of the active prime window.
-/
abbrev activeWindowLower (Y : ℝ) : ℝ := d.majorantModel.activeWindowLower Y

/-- the closed upper boundary of the active prime window.
-/
abbrev activeWindowUpper (Y : ℝ) : ℝ := d.majorantModel.activeWindowUpper Y

/-- every active prime in the literal common window.
-/
abbrev activeWindowPrimes (Y : ℝ) : Finset ℕ :=
  d.majorantModel.activeWindowPrimes Y

/-- the reciprocal mass of the full active window.
-/
abbrev activeWindowMass (Y : ℝ) : ℝ := d.majorantModel.activeWindowMass Y

/-- the retained word length at real output scales.
-/
abbrev activeWordLength (Y : ℝ) : ℕ := d.majorantModel.activeWordLength Y

/-- the literal integer sample size.
-/
abbrev activeSampleSizeNat (Y : ℕ) : ℕ := d.majorantModel.activeSampleSizeNat Y

/-- dilation at natural output scales.
-/
abbrev dilationNat (Y : ℕ) : ℕ := d.majorantModel.dilationNat Y

/-- retained word length at natural output scales.
-/
abbrev wordLengthNat (Y : ℕ) : ℕ := d.majorantModel.wordLengthNat Y

/-- the actual dilation CRT modulus.
-/
abbrev modulusNat (Y : ℕ) : ℕ := d.majorantModel.modulusNat Y

/-- the literal ceiling padding after the word.
-/
abbrev tailPaddingNat (B Y : ℕ) : ℕ := d.majorantModel.tailPaddingNat B Y

/-- the actual retained word plus ceiling padding.
-/
abbrev truncationLengthNat (B Y : ℕ) : ℕ := d.majorantModel.truncationLengthNat B Y

/-- the total active mass diverges.
-/
theorem activeScale_tendsto : Tendsto d.activeScale atTop atTop :=
  d.majorantModel.activeScale_tendsto

/-- the dilation is positive at every scale.
-/
theorem dilationNat_pos (Y : ℕ) : 0 < d.dilationNat Y :=
  d.majorantModel.dilationNat_pos Y

/-- the actual CRT modulus is positive.
-/
theorem modulusNat_pos (Y : ℕ) : 0 < d.modulusNat Y :=
  d.majorantModel.modulusNat_pos Y

/-- the retained word length diverges.
-/
theorem wordLengthNat_tendsto : Tendsto d.wordLengthNat atTop atTop :=
  d.majorantModel.wordLengthNat_tendsto

/-- the integer sample size diverges.
-/
theorem activeSampleSizeNat_tendsto : Tendsto d.activeSampleSizeNat atTop atTop :=
  d.majorantModel.activeSampleSizeNat_tendsto

/-- the complete active window has asymptotically full
mass relative to the total active mass.
-/
theorem activeWindowMass_ratio_tendsto_one :
    Tendsto (fun Y : ℝ => d.activeWindowMass Y / d.activeScale Y)
      atTop (𝓝 1) :=
  d.majorantModel.activeWindowMass_ratio_tendsto_one

/-- the retained word length is negligible relative
to the original output scale.
-/
theorem wordLengthNat_div_scale_tendsto_zero :
    Tendsto (fun Y : ℕ => (d.wordLengthNat Y : ℝ) / (Y : ℝ))
      atTop (𝓝 0) :=
  d.majorantModel.wordLengthNat_div_scale_tendsto_zero

/-- the literal CRT modulus is negligible relative
to the literal integer sample size.
-/
theorem modulusNat_div_sampleSize_tendsto_zero :
    Tendsto (fun Y : ℕ => (d.modulusNat Y : ℝ) / (d.activeSampleSizeNat Y : ℝ))
      atTop (𝓝 0) :=
  d.majorantModel.modulusNat_div_sampleSize_tendsto_zero

/-- the actual truncation remains negligible
relative to the output scale.
-/
theorem truncationLengthNat_div_scale_tendsto_zero {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℕ => (d.truncationLengthNat B Y : ℝ) / (Y : ℝ))
      atTop (𝓝 0) :=
  d.majorantModel.truncationLengthNat_div_scale_tendsto_zero hB

end LambertDigits.MultiValue.Model.MultiValueData

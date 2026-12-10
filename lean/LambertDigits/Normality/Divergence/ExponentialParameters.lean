import LambertDigits.Normality.Divergence.ActiveScales
import LambertDigits.Normality.Divergence.ActiveMoment
import LambertDigits.Foundations.Canonical.Resonance_Geometry.IndependentFoundation.EntropyTransfer.DilationCRTModulus

/-! The literal exponential parameters for the divergence class.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv
variable {a : ℕ}

/-- Paper: par:orders, dilation at natural output scales.
-/
abbrev dilationNat (d : MStarDataDiv a) (Y : ℕ) : ℕ := d.activeDilation (Y : ℝ)
/-- Paper: par:orders, floor of the square of the active mass.
-/
abbrev wordLengthNat (d : MStarDataDiv a) (Y : ℕ) : ℕ := d.activeWordLength (Y : ℝ)
/-- Paper: par:orders, literal dilation CRT modulus.
-/
def modulusNat (d : MStarDataDiv a) (Y : ℕ) : ℕ :=
  LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus (d.dilationNat Y)
/-- Paper: par:orders, extra digits after the retained word.
-/
def tailPaddingNat (d : MStarDataDiv a) (B Y : ℕ) : ℕ :=
  ⌈4 * d.activeScale (Y : ℝ) / (d.tailExponent * Real.log (B : ℝ))⌉₊
/-- Paper: par:orders, actual truncation length.
-/
def truncationLengthNat (d : MStarDataDiv a) (B Y : ℕ) : ℕ :=
  d.wordLengthNat Y + d.tailPaddingNat B Y

/-- Paper: par:orders, dilation positivity on every scale.
-/
theorem dilationNat_pos (d : MStarDataDiv a) (Y : ℕ) : 0 < d.dilationNat Y :=
  d.activeDilation_pos (Y : ℝ)
/-- Paper: par:orders, positivity of the actual modulus.
-/
theorem modulusNat_pos (d : MStarDataDiv a) (Y : ℕ) : 0 < d.modulusNat Y :=
  LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus_pos _
/-- Paper: par:orders, retained word length diverges.
-/
theorem wordLengthNat_tendsto (d : MStarDataDiv a) :
    Tendsto d.wordLengthNat atTop atTop :=
  d.activeWordLength_tendsto.comp tendsto_natCast_atTop_atTop

set_option pp.fullNames true
#check @dilationNat_pos
#print axioms dilationNat_pos
#check @modulusNat_pos
#print axioms modulusNat_pos
#check @wordLengthNat_tendsto
#print axioms wordLengthNat_tendsto
end MStarDataDiv
end LambertDigits.Normality.Divergence

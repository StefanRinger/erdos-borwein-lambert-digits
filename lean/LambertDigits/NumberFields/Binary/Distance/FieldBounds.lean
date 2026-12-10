import LambertDigits.NumberFields.Binary.PrimeData
import LambertDigits.NumberFields.Binary.Distance.Conditions

/-! # Genuine number-field instances of the finite distance bounds

Cases I--III. Every class mass and every finite
exponent distribution is the actual one constructed from the field.
-/
noncomputable section
open LambertDigits.NumberFields.Ideals
open scoped Classical NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The nonzero-parity cases use the genuine gcd resonance lattice. -/
def fieldUnbalancedBounds (h : HasBinaryValues K) (hdegree : 2 ≤ Module.finrank ℚ K)
    (hparity : (fieldBinaryAction K h).parityMean ≠ 0) :
    Distance.PhaseBounds (fieldExponentPrimeData K h) (fieldBinaryAction K h).gcd :=
  Classical.choice (Distance.phaseBounds_unbalanced (fieldBinaryAction K h)
    (fieldExponentPrimeData K h) rfl
    (by simpa only [fieldRoots_fintypeCard] using hdegree) hparity)

/-- The actual parity-character case uses the half-integer lattice. -/
def fieldCaseIIBounds (h : HasBinaryValues K) (hdegree : 2 ≤ Module.finrank ℚ K)
    (hcase : (fieldBinaryAction K h).CaseII) :
    Distance.PhaseBounds (fieldExponentPrimeData K h) 2 :=
  Classical.choice (Distance.phaseBounds_caseII (fieldBinaryAction K h)
    (fieldExponentPrimeData K h) rfl
    (by simpa only [fieldRoots_fintypeCard] using hdegree) hcase)

/-- The gcd-one statement also supplies the off-half-arc input used
before the extra near-half analysis in case IV. -/
def fieldHalfArcBounds (h : HasBinaryValues K) (hdegree : 2 ≤ Module.finrank ℚ K)
    (hgcd : (fieldBinaryAction K h).gcd = 1) :
    Distance.PhaseBounds (fieldExponentPrimeData K h) 2 :=
  Classical.choice (Distance.phaseBounds_half (fieldBinaryAction K h)
    (fieldExponentPrimeData K h) rfl
    (by simpa only [fieldRoots_fintypeCard] using hdegree) hgcd)

end LambertDigits.NumberFields.Binary

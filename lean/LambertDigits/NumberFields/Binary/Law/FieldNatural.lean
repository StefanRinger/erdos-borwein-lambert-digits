import LambertDigits.NumberFields.Binary.Law.NaturalResonance
import LambertDigits.NumberFields.Binary.Law.FieldHighFrequency

/-! # Complete original natural laws in the nonzero-parity cases

Cases I and III. The series is the actual ideal
Lambert value of the given number field. All distance and pair inputs
are discharged by the preceding finite-class arguments.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The actual field series has its original circle and natural word laws in cases I and III. -/
theorem field_natural_laws_unbalanced (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hparity : (fieldBinaryAction K h).parityMean ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    (fieldData K h).allScaleLaw r ∧ (fieldData K h).naturalWordLaw r ∧
      (fieldData K h).unrestrictedNaturalWordLaw r :=
  Law.naturalConditionalResonance (fieldData K h) r hr
    (fun R _ => field_paperExcess_unbalanced K h hdegree hparity hr R)

/-- Cases I and III: the actual ideal Lambert value is not normal.
-/
theorem idealLambert_notNormal_unbalanced (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hparity : (fieldBinaryAction K h).parityMean ≠ 0) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  have hn := Law.notNormal_of_paperExcess (fieldData K h) 1 (by decide)
    (fun R _ => field_paperExcess_unbalanced K h hdegree hparity (by decide : 0 < 1) R)
  simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat] using hn

#print axioms field_natural_laws_unbalanced
#print axioms idealLambert_notNormal_unbalanced
end LambertDigits.NumberFields.Binary

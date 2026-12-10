import LambertDigits.NumberFields.Binary.Law.NaturalResonance
import LambertDigits.NumberFields.Binary.Law.FieldIVHighFrequency

/-! # Complete original natural laws in the fourth arithmetic case

Case IV. The series is the actual ideal
Lambert value of the given number field. All distance and pair inputs
are discharged by the preceding finite-class arguments.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The actual field series has its original circle and natural word laws in case IV. -/
theorem field_natural_laws_caseIV (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hIV : (fieldBinaryAction K h).CaseIV)
    (r : ℕ) (hr : 0 < r) :
    (fieldData K h).allScaleLaw r ∧ (fieldData K h).naturalWordLaw r ∧
      (fieldData K h).unrestrictedNaturalWordLaw r :=
  Law.naturalConditionalResonance (fieldData K h) r hr
    (fun R _ => field_paperExcess_caseIV K h hdegree hIV hr R)

/-- Case IV: the actual ideal Lambert value is not normal.
-/
theorem idealLambert_notNormal_caseIV (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hIV : (fieldBinaryAction K h).CaseIV) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  have hn := Law.notNormal_of_paperExcess (fieldData K h) 1 (by decide)
    (fun R _ => field_paperExcess_caseIV K h hdegree hIV (by decide : 0 < 1) R)
  simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat] using hn

#print axioms field_natural_laws_caseIV
#print axioms idealLambert_notNormal_caseIV
end LambertDigits.NumberFields.Binary

import LambertDigits.NumberFields.Binary.Law.CaseIIAssembly
import LambertDigits.NumberFields.Binary.Law.SignedLow
import LambertDigits.NumberFields.Binary.Law.NaturalResonance
import LambertDigits.NumberFields.Binary.CaseIICharacter

/-! # The complete arithmetic Case II conclusion

The actual group parity character supplies the actual Dirichlet
character needed for the signed low arc. All pair and source inputs
are discharged before applying the existing circle-law conclusion.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- Case II: the actual weighted pair excess
vanishes at slope one, with no character or analytic premise.
-/
theorem field_paperExcess_caseII (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hcase : (fieldBinaryAction K h).CaseII)
    (R : ℕ) : Tendsto ((fieldData K h).paperExcess 1 R) atTop (𝓝 0) := by
  obtain ⟨q, hq, χ, _hquad, hnon, P₀, hS₀, hχ⟩ := exists_caseII_character K h hcase
  apply field_caseII_paperExcess_of_signed K h hdegree hcase R
  intro γ _hγ ε hε
  exact Law.caseIISignedLowUniform (fieldData K h)
    ((fieldBinaryAction K h).caseII_gcd_one hcase) hq χ hnon P₀ hS₀ hχ R γ ε hε

/-- The original binary circle and word laws hold in actual Case II. -/
theorem field_natural_laws_caseII (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hcase : (fieldBinaryAction K h).CaseII) :
    (fieldData K h).allScaleLaw 1 ∧ (fieldData K h).naturalWordLaw 1 ∧
      (fieldData K h).unrestrictedNaturalWordLaw 1 :=
  Law.naturalConditionalResonance (fieldData K h) 1 (by decide)
    (fun R _ => field_paperExcess_caseII K h hdegree hcase R)

/-- Case II: the actual ideal Lambert value
is not binary normal; all parity-character and low-arc inputs are proved.
-/
theorem idealLambert_notNormal_caseII (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hcase : (fieldBinaryAction K h).CaseII) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  have hn := Law.notNormal_of_paperExcess (fieldData K h) 1 (by decide)
    (fun R _ => field_paperExcess_caseII K h hdegree hcase R)
  simpa only [pow_one, fieldData_series K h 2 (by decide), Nat.cast_ofNat] using hn

#print axioms field_paperExcess_caseII
#print axioms field_natural_laws_caseII
#print axioms idealLambert_notNormal_caseII
end LambertDigits.NumberFields.Binary

import LambertDigits.NumberFields.Ideals.IdealAllowedValues
import LambertDigits.NumberFields.Ideals.GaloisValues
import LambertDigits.Applications.Classical.IdealsSeries

/-! # The complete integer-base endpoints for arbitrary number fields

The density input is proved from actual orbit-field zeta functions and
finite moments. Every coefficient in these statements is the genuine
ideal-divisor coefficient, including all exceptional local factors.
-/

noncomputable section
open scoped Classical NumberField
namespace LambertDigits.NumberFields.Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- the exact normality criterion in every
integer base at least three, with the actual splitting-field value set.
-/
theorem idealLambert_normal_iff_independent (B : ℕ) (hB : 3 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ∃ v ∈ valueSet K, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K (by omega : 2 ≤ B)]
  exact LambertDigits.MultiValue.Model.normal_iff_independent_allowed_value (idealAllowedData K) hB
    (fun n hn => (idealAllowedData_coeff K hn).symm)
    (valueSet K) (valueSet_nonempty K) (fun v hv => (valueSet_bounds K hv).1)
    (idealAllowedData_used_values K) (fun v hv => idealAllowedData_valueSet_shares K hv)

/-- in base two an occurring active value that
is not a power of two suffices for normality of the actual Lambert value.
-/
theorem idealLambert_binary_normal_of_not_power {v : ℕ}
    (hv : v ∈ valueSet K) (hpow : ¬∃ e : ℕ, v = 2 ^ e) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  change LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K ((2 : ℕ) : ℝ))
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K (by decide : 2 ≤ 2)]
  obtain ⟨b, hb, hshare⟩ := valueSet_hasPositiveMassShare K hv
  apply LambertDigits.MultiValue.Model.multiValue_binary_normal_of_not_power (idealMultiValueData K)
    (fun n hn => (idealMultiValueData_coeff K hn).symm) b _ hshare
  simpa only [hb] using hpow

/-- specializing the new criterion to a Galois
field gives exactly the existing degree-plus-one criterion.
-/
theorem idealLambert_galois_normal_iff [IsGalois ℚ K] (B : ℕ) (hB : 3 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (Module.finrank ℚ K + 1) B :=
  (idealLambert_normal_iff_independent K B hB).trans (galois_exists_independent_value_iff K B)

#print axioms idealLambert_normal_iff_independent
#print axioms idealLambert_binary_normal_of_not_power
#print axioms idealLambert_galois_normal_iff
end LambertDigits.NumberFields.Ideals

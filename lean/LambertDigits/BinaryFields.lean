import LambertDigits.NumberFields.Binary.Endpoints
import LambertDigits.NumberFields

/-! # Complete binary normality of ideal Lambert series
-/
noncomputable section
open scoped NumberField
universe u
namespace LambertDigits

/-- every non-Galois number field whose actual
splitting-field root values are all powers of two has a nonnormal
binary ideal Lambert value. The fourth case has no extra assumption.
-/
theorem non_galois_binary_lambert_not_normal
    (K : Type u) [Field K] [NumberField K] (hNG : ¬ IsGalois ℚ K)
    (hvalues : ∀ v ∈ numberFieldValues K, ∃ e : ℕ, v = 2 ^ e) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) :=
  LambertDigits.NumberFields.Binary.idealLambert_notNormal_nonGalois K hNG hvalues

/-- in every number field, including the Galois
case, binary-power root values force nonnormality of the actual series.
-/
theorem number_field_binary_lambert_not_normal_of_powers
    (K : Type u) [Field K] [NumberField K]
    (hvalues : ∀ v ∈ numberFieldValues K, ∃ e : ℕ, v = 2 ^ e) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) :=
  LambertDigits.NumberFields.Binary.idealLambert_notNormal_of_binary_values K hvalues

/-- the actual binary ideal Lambert value is
normal exactly when an occurring active root value is not a power of two.
-/
theorem number_field_binary_lambert_normal_iff_not_power
    (K : Type u) [Field K] [NumberField K] :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) ↔
      ∃ v ∈ numberFieldValues K, ¬∃ e : ℕ, v = 2 ^ e :=
  LambertDigits.NumberFields.Binary.idealLambert_binary_normal_iff_not_power K

/-- binary normality of the actual ideal Lambert
value is equivalent to multiplicative independence of an occurring
active splitting-field root value from two.
-/
theorem number_field_binary_lambert_normal_iff
    (K : Type u) [Field K] [NumberField K] :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) ↔
      ∃ v ∈ numberFieldValues K,
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v 2 :=
  LambertDigits.NumberFields.Binary.idealLambert_binary_normal_iff_independent K

/-- for every number field and every integer
base at least two, normality is exactly the corrected root-value
independence criterion. No arithmetic premise remains.
-/
theorem number_field_lambert_normal_iff_all_bases
    (K : Type u) [Field K] [NumberField K] (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ∃ v ∈ numberFieldValues K,
        LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent v B :=
  LambertDigits.NumberFields.Binary.idealLambert_normal_iff_independent_all_bases K B hB

#print axioms non_galois_binary_lambert_not_normal
#print axioms number_field_binary_lambert_not_normal_of_powers
#print axioms number_field_binary_lambert_normal_iff_not_power
#print axioms number_field_binary_lambert_normal_iff
#print axioms number_field_lambert_normal_iff_all_bases
end LambertDigits

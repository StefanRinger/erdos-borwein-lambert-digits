import LambertDigits.NumberFields.Examples.CubicNormality

/-! # The concrete non-Galois cubic example

The example in `rem:field-examples` (Remark 9.14).
The degree and the non-Galois property suffice: no hypothesis identifying
the root permutation group is added.
-/

noncomputable section
open scoped NumberField

namespace LambertDigits
universe u

/-- `rem:field-examples`, the complete fixed-root
values of every non-Galois cubic field are exactly one, two and four.
-/
theorem nongalois_cubic_field_values (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hNG : ¬ IsGalois ℚ K) :
    LambertDigits.NumberFields.Ideals.fullValueSet K = {1, 2, 4} ∧
      LambertDigits.NumberFields.Ideals.valueSet K = {2, 4} :=
  ⟨LambertDigits.NumberFields.Examples.nonGalois_cubic_full_values K hdegree hNG,
    LambertDigits.NumberFields.Examples.nonGalois_cubic_active_values K hdegree hNG⟩

/-- `rem:field-examples`, the corresponding
actual splitting-field group proportions are one third, one half,
and one sixth.
-/
theorem nongalois_cubic_field_value_proportions
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hNG : ¬ IsGalois ℚ K) :
    LambertDigits.NumberFields.Examples.fieldValueProportion K 1 = (1/3:ℝ) ∧
      LambertDigits.NumberFields.Examples.fieldValueProportion K 2 = (1/2:ℝ) ∧
        LambertDigits.NumberFields.Examples.fieldValueProportion K 4 = (1/6:ℝ) :=
  LambertDigits.NumberFields.Examples.nonGalois_cubic_value_proportions K hdegree hNG

/-- `rem:field-examples`, in every integer base
at least two the non-Galois cubic ideal Lambert series is normal
precisely when that base is not a power of two.
-/
theorem nongalois_cubic_lambert_normal_iff
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hNG : ¬ IsGalois ℚ K)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.idealLambertValue K B) ↔
      ¬ ∃ e : ℕ, B = 2^e :=
  LambertDigits.NumberFields.Examples.nonGalois_cubic_normal_iff K hdegree hNG B hB

end LambertDigits

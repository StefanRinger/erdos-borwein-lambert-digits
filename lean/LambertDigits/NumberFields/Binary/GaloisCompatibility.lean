import LambertDigits.NumberFields.Binary.Local
import LambertDigits.Distribution.GaloisClassification

/-! # Compatibility with the previously proved Galois classification

the actual binary-value hypothesis reduces the
Galois case directly to the existing complete classification.
-/
noncomputable section
open scoped Classical NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The Galois binary case is the already proved degree-plus-one resonance. -/
theorem idealLambert_notNormal_galois (h : HasBinaryValues K) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Applications.Classical.idealLambertValue K 2) := by
  obtain ⟨m, hm, hdegree⟩ := binary_degree K h
  intro hn
  have hind := (LambertDigits.Distribution.galoisIntegerClassification K 2 (by decide)).mp hn
  apply hind 1 m (by decide) hm
  simpa only [pow_one] using hdegree

#print axioms idealLambert_notNormal_galois
end LambertDigits.NumberFields.Binary

import LambertDigits.NumberFields.Binary.NormalEmbeddingCounts
import LambertDigits.NumberFields.Binary.QuadraticCompositum

/-! # Exact complete splitting in a genuine compositum

The same actual Frobenius works in all three normal subfields. Its
pointwise fixing condition turns the prime splitting condition in the
compositum into the intersection of the two splitting conditions.
-/

noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'

namespace LambertDigits.NumberFields.Binary

/-- A finite exceptional set for the exact pointwise splitting test. -/
def normalSplitExceptions (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  idealRamifiedPrimes K ∪ localFrobeniusExceptions K

variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
  (A B : IntermediateField ℚ E) [IsGalois ℚ A] [IsGalois ℚ B]

/-- Complete splitting in an actual normal intermediate field means
that the common actual Frobenius belongs to its fixing subgroup. -/
theorem primeFrobenius_mem_fixing_iff {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ normalSplitExceptions A) (Q : IdealPrimesAbove E p) :
    primeFrobenius E hp Q ∈ A.fixingSubgroup ↔ p ∈ idealCompletelySplitPrimes A := by
  have hu : p ∉ idealRamifiedPrimes A := fun h => hgood (mem_union_left _ h)
  have hf : p ∉ localFrobeniusExceptions A := fun h => hgood (mem_union_right _ h)
  rw [IntermediateField.mem_fixingSubgroup_iff]
  have h := primeFrobenius_fixes_iff_split A E hp hu hf Q
  simpa only [Subtype.forall, IntermediateField.algebraMap_apply] using h

/-- The explicit finite union needed by the common splitting identity. -/
def compositumSplitExceptions : Finset ℕ :=
  normalSplitExceptions A ∪ normalSplitExceptions B ∪
    normalSplitExceptions (A ⊔ B : IntermediateField ℚ E)

/-- complete splitting in the actual compositum is
exactly simultaneous complete splitting, away from explicit finite exceptions.
-/
theorem completelySplit_compositum_iff {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ compositumSplitExceptions A B) :
    p ∈ idealCompletelySplitPrimes (A ⊔ B : IntermediateField ℚ E) ↔
      p ∈ idealCompletelySplitPrimes A ∧ p ∈ idealCompletelySplitPrimes B := by
  let Q : IdealPrimesAbove E p :=
    idealPrimeEnumeration E p ⟨0, idealPrimeNumber_pos E hp⟩
  have hA : p ∉ normalSplitExceptions A := fun h =>
    hgood (mem_union_left _ (mem_union_left _ h))
  have hB : p ∉ normalSplitExceptions B := fun h =>
    hgood (mem_union_left _ (mem_union_right _ h))
  have hAB : p ∉ normalSplitExceptions (A ⊔ B : IntermediateField ℚ E) := fun h =>
    hgood (mem_union_right _ h)
  rw [← primeFrobenius_mem_fixing_iff (A ⊔ B) hp hAB Q,
    fixing_compositum_iff, primeFrobenius_mem_fixing_iff A hp hA Q,
    primeFrobenius_mem_fixing_iff B hp hB Q]

#print axioms primeFrobenius_mem_fixing_iff
#print axioms completelySplit_compositum_iff
end LambertDigits.NumberFields.Binary

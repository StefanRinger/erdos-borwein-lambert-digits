import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.NumberField.Basic

/-! # The genuine compositum with a quadratic number field

If the quadratic field is not contained in a Galois field, their
compositum has exactly twice the degree. An automorphism fixes the
compositum precisely when it fixes both fields, giving the algebraic
intersection identity behind the split-prime argument.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LambertDigits.NumberFields.Binary

variable {E : Type*} [Field E] [NumberField E]
  (A B : IntermediateField ℚ E)

/-- A quadratic intermediate field has no proper nontrivial intersection. -/
theorem quadratic_inf_eq_bot (hB : Module.finrank ℚ B = 2) (hBA : ¬ B ≤ A) :
    A ⊓ B = ⊥ := by
  have hd : Module.finrank ℚ (A ⊓ B : IntermediateField ℚ E) ∣ 2 := by
    rw [← hB]
    exact IntermediateField.finrank_dvd_of_le_right inf_le_right
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact IntermediateField.finrank_eq_one_iff.mp h
  · have he : A ⊓ B = B := IntermediateField.eq_of_le_of_finrank_eq inf_le_right
      (h.trans hB.symm)
    exact (hBA (he ▸ inf_le_left)).elim

/-- a quadratic field outside a Galois field is
linearly disjoint from it over the rationals.
-/
theorem quadratic_linearDisjoint [IsGalois ℚ A]
    (hB : Module.finrank ℚ B = 2) (hBA : ¬ B ≤ A) : A.LinearDisjoint B :=
  IntermediateField.LinearDisjoint.of_inf_eq_bot (quadratic_inf_eq_bot A B hB hBA)

/-- The actual compositum degree is twice the original Galois degree. -/
theorem quadratic_compositum_degree [IsGalois ℚ A]
    (hB : Module.finrank ℚ B = 2) (hBA : ¬ B ≤ A) :
    Module.finrank ℚ (A ⊔ B : IntermediateField ℚ E) = 2 * Module.finrank ℚ A := by
  rw [(quadratic_linearDisjoint A B hB hBA).finrank_sup, hB, Nat.mul_comm]

/-- The actual pointwise stabilizer of the compositum is the
intersection of the two actual pointwise stabilizers. -/
theorem fixing_compositum_iff (σ : E ≃ₐ[ℚ] E) :
    σ ∈ (A ⊔ B).fixingSubgroup ↔
      σ ∈ A.fixingSubgroup ∧ σ ∈ B.fixingSubgroup := by
  rw [IntermediateField.fixingSubgroup_sup]
  rfl

#print axioms quadratic_inf_eq_bot
#print axioms quadratic_linearDisjoint
#print axioms quadratic_compositum_degree
#print axioms fixing_compositum_iff
end LambertDigits.NumberFields.Binary

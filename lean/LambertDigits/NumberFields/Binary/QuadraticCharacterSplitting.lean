import LambertDigits.NumberFields.Binary.CyclotomicFrobenius
import LambertDigits.NumberFields.Binary.CompositumSplitting

/-! # The exact prime splitting law of the character's quadratic field

The field is the concrete cyclotomic kernel fixed field. The character
value at every prime outside an explicit finite set is positive exactly
when that prime splits completely in this field.
-/

noncomputable section
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1100] IntermediateField.algebra'

namespace LambertDigits.NumberFields.Binary

variable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual finite exceptions: modulus divisors and the normal-field
splitting exceptions of the constructed field. -/
def quadraticCharacterExceptions : Finset ℕ :=
  q.primeFactors ∪ normalSplitExceptions (quadraticCharacterField q χ)

/-- the original Dirichlet character detects actual
complete splitting in its explicitly constructed cyclotomic fixed field.
-/
theorem quadraticCharacter_split_iff {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ quadraticCharacterExceptions q χ) :
    p ∈ idealCompletelySplitPrimes (quadraticCharacterField q χ) ↔ χ p = 1 := by
  let C := CyclotomicField q ℚ
  let Q : IdealPrimesAbove C p :=
    idealPrimeEnumeration C p ⟨0, idealPrimeNumber_pos C hp⟩
  have hpq : ¬ p ∣ q := by
    intro hd
    exact hgood (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne q⟩))
  have hF : p ∉ normalSplitExceptions (quadraticCharacterField q χ) :=
    fun h => hgood (mem_union_right _ h)
  rw [← primeFrobenius_mem_fixing_iff (quadraticCharacterField q χ) hp hF Q]
  exact quadraticCharacterField_primeFrobenius_fixing_iff q χ hp hpq Q

/-- The field, its degree two, and its actual prime splitting law are
all supplied without a primitive-character or reciprocity hypothesis. -/
theorem quadraticCharacterField_spec (hquad : χ.IsQuadratic) (hnon : χ ≠ 1) :
    Module.finrank ℚ (quadraticCharacterField q χ) = 2 ∧
      ∀ p : ℕ, p.Prime → p ∉ quadraticCharacterExceptions q χ →
        (p ∈ idealCompletelySplitPrimes (quadraticCharacterField q χ) ↔ χ p = 1) :=
  ⟨quadraticCharacterField_degree q χ hquad hnon,
    fun _ hp hgood => quadraticCharacter_split_iff q χ hp hgood⟩

#print axioms quadraticCharacter_split_iff
#print axioms quadraticCharacterField_spec
end LambertDigits.NumberFields.Binary

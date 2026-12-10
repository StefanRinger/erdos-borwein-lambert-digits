import LambertDigits.NumberFields.Binary.ContainedCharactersFinite

/-! # The genuine primitive inducer of a contained quadratic character

The original character and its primitive inducer agree at every prime
larger than the original modulus. Its actual image field therefore
detects the inducer, placing that code in the fixed finite family.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LambertDigits.NumberFields.Binary

/-- The literal primitive conductor and character, as a dependent code. -/
def primitiveCharacterCode {q : ℕ} (χ : DirichletCharacter ℂ q) : CharacterCode :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

theorem primitiveCharacterCode_pos {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : 0 < (primitiveCharacterCode χ).1 :=
  Nat.pos_of_ne_zero χ.conductor_ne_zero

theorem primitiveCharacterCode_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : (primitiveCharacterCode χ).1 ≤ q :=
  Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level

theorem primitiveCharacter_quadratic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) :
    χ.primitiveCharacter.IsQuadratic := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_pow, χ.changeLevel_primitiveCharacter,
    MulChar.isQuadratic_iff_sq_eq_one.mp hχ, map_one]

theorem primitiveCharacter_nonprincipal {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro heq
  have h := χ.changeLevel_primitiveCharacter
  rw [heq, map_one] at h
  exact hχ h.symm

/-- Large primes avoid every modulus divisor, so induction changes no value. -/
theorem primitiveCharacter_prime_value {q p : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hqp : q < p) :
    χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod q) := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hqp) (Nat.le_of_dvd (NeZero.pos q) hd))
  have hcop' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hcop'

/-- Two actual characters with the same primitive code agree away from
both original moduli. This is the finite-representative bridge. -/
theorem same_primitive_code_prime_values {q r p : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hcode : primitiveCharacterCode χ = primitiveCharacterCode ψ)
    (hp : p.Prime) (hqp : q < p) (hrp : r < p) :
    χ (p : ZMod q) = ψ (p : ZMod r) := by
  rw [← primitiveCharacter_prime_value χ hp hqp,
    ← primitiveCharacter_prime_value ψ hp hrp]
  exact congrArg (fun x : CharacterCode => x.2 (p : ZMod x.1)) hcode

/-- The primitive inducer of every genuinely contained quadratic
character lies in the one fixed finite exceptional family. -/
theorem primitiveCharacterCode_mem_containedCharacterExceptions
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hquad : χ.IsQuadratic)
    (hembed : Nonempty (quadraticCharacterField q χ →ₐ[ℚ] L)) :
    primitiveCharacterCode χ ∈ containedCharacterExceptions L := by
  rw [containedCharacterExceptions, Set.Finite.mem_toFinset]
  obtain ⟨φ⟩ := hembed
  let S := quadraticCharacterExceptions q χ ∪
    imageSplitExceptions (quadraticCharacterField q χ) L φ
  refine ⟨primitiveCharacterCode_pos χ, χ.primitiveCharacter_isPrimitive,
    primitiveCharacter_quadratic χ hquad, φ.fieldRange, max q (S.sup id), ?_⟩
  intro p hp hlarge
  have hqp : q < p := (le_max_left _ _).trans_lt hlarge
  have hsup : S.sup id < p := (le_max_right _ _).trans_lt hlarge
  have hnot : p ∉ S := fun hs => (not_le_of_gt hsup) (Finset.le_sup (f := id) hs)
  have hchar : p ∉ quadraticCharacterExceptions q χ := fun hs => hnot (mem_union_left _ hs)
  have himage : p ∉ imageSplitExceptions (quadraticCharacterField q χ) L φ :=
    fun hs => hnot (mem_union_right _ hs)
  change p ∈ idealCompletelySplitPrimes φ.fieldRange ↔
    χ.primitiveCharacter (p : ZMod χ.conductor) = 1
  rw [primitiveCharacter_prime_value χ hp hqp]
  exact (completelySplit_image_iff (quadraticCharacterField q χ) L φ hp himage).trans
    (quadraticCharacter_split_iff q χ hp hchar)

#print axioms same_primitive_code_prime_values
#print axioms primitiveCharacterCode_mem_containedCharacterExceptions
end LambertDigits.NumberFields.Binary

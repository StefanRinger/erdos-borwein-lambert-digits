import LambertDigits.Partial.PrimitiveRealCharacters
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Primitive characters are determined by their large prime values

Dirichlet's theorem in the actual common modulus identifies the induced
characters. Primitivity then identifies both modulus and character.
-/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Binary

/-- Agreement at every sufficiently large prime identifies the genuine
characters induced to their common product modulus. -/
theorem induced_characters_eq_of_large_primes {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) (P : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → P < p → χ (p : ZMod m) = ψ (p : ZMod n)) :
    χ.changeLevel (Nat.dvd_mul_right m n) = ψ.changeLevel (Nat.dvd_mul_left n m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
  apply MulChar.ext
  intro u
  obtain ⟨p, hpP, hp, hpu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit P
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hpu,
    ZMod.cast_natCast (Nat.dvd_mul_right m n),
    ZMod.cast_natCast (Nat.dvd_mul_left n m)]
  exact hprime p hp hpP

/-- Large-prime values identify both the primitive modulus and the
primitive character, as an equality in the literal dependent sum. -/
theorem primitive_characters_eq_of_large_primes {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (P : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → P < p → χ (p : ZMod m) = ψ (p : ZMod n)) :
    (⟨m, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨n, ψ⟩ :=
  LambertDigits.Partial.primitiveCharactersEqOfInducedEq hm hn χ ψ hχ hψ
    (induced_characters_eq_of_large_primes hm hn χ ψ P hprime)

/-- For quadratic characters outside their modulus divisors, the positive
sign alone determines the complete value. -/
theorem quadratic_character_value_eq_of_one_iff {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) (hmp : m < p) (hnp : n < p)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic)
    (heq : χ (p : ZMod m) = 1 ↔ ψ (p : ZMod n) = 1) :
    χ (p : ZMod m) = ψ (p : ZMod n) := by
  have hcopm : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hmp) (Nat.le_of_dvd hm hd))
  have hcopn : p.Coprime n := hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hnp) (Nat.le_of_dvd hn hd))
  have hχ0 : χ (p : ZMod m) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime _ _).mpr hcopm)
  have hψ0 : ψ (p : ZMod n) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime _ _).mpr hcopn)
  rcases (hχ (p : ZMod m)).resolve_left hχ0 with h | h
  · exact h.trans (heq.mp h).symm
  · have hn1 : ψ (p : ZMod n) ≠ 1 := by
      intro ht
      have he := heq.mpr ht
      rw [h] at he
      norm_num at he
    exact h.trans (((hψ (p : ZMod n)).resolve_left hψ0).resolve_left hn1).symm

#print axioms primitive_characters_eq_of_large_primes
#print axioms quadratic_character_value_eq_of_one_iff
end LambertDigits.NumberFields.Binary

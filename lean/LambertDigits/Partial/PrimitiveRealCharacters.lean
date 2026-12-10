import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-! # Primitive real characters on their actual common induced modulus -/

noncomputable section
open scoped Classical
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), equality of
two primitive characters induced to the common product modulus forces
equality of both conductors and the actual primitive characters. -/
theorem primitiveCharactersEqOfInducedEq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (heq : χ.changeLevel (Nat.dvd_mul_right m n) =
      ψ.changeLevel (Nat.dvd_mul_left n m)) :
    (⟨m, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨n, ψ⟩ := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
  have hmn : m = n := by
    calc
      m = χ.conductor := hχ.symm
      _ = (χ.changeLevel (Nat.dvd_mul_right m n)).conductor :=
        (χ.conductor_changeLevel _).symm
      _ = (ψ.changeLevel (Nat.dvd_mul_left n m)).conductor := congrArg _ heq
      _ = ψ.conductor := ψ.conductor_changeLevel _
      _ = n := hψ
  subst n
  have hchars : χ = ψ := DirichletCharacter.changeLevel_injective
    (Nat.dvd_mul_right m m) heq
  cases hchars
  rfl

/-- Paper: def:half-character-case (Definition E.17), inducing a
real character to any positive multiple preserves its real values. -/
theorem quadraticCharacterChangeLevel {m n : ℕ} (hmn : m ∣ n)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic) :
    (χ.changeLevel hmn).IsQuadratic := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  rw [← map_pow]
  rw [MulChar.isQuadratic_iff_sq_eq_one.mp hχ, map_one]

/-- Paper: def:half-character-case (Definition E.17), the product
of distinct primitive real characters is nonprincipal after both are
induced to the same common product modulus. -/
theorem distinctPrimitiveRealProductNonprincipal {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hχreal : χ.IsQuadratic) (hψreal : ψ.IsQuadratic)
    (hne : (⟨m, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨n, ψ⟩) :
    χ.changeLevel (Nat.dvd_mul_right m n) *
      ψ.changeLevel (Nat.dvd_mul_left n m) ≠ 1 := by
  intro hprod
  have hsq : ψ.changeLevel (Nat.dvd_mul_left n m) *
      ψ.changeLevel (Nat.dvd_mul_left n m) = 1 := by
    simpa only [pow_two] using MulChar.isQuadratic_iff_sq_eq_one.mp
      (quadraticCharacterChangeLevel (Nat.dvd_mul_left n m) ψ hψreal)
  have heq : χ.changeLevel (Nat.dvd_mul_right m n) =
      ψ.changeLevel (Nat.dvd_mul_left n m) := by
    calc
      _ = χ.changeLevel (Nat.dvd_mul_right m n) *
          (ψ.changeLevel (Nat.dvd_mul_left n m) *
            ψ.changeLevel (Nat.dvd_mul_left n m)) := by rw [hsq, mul_one]
      _ = (χ.changeLevel (Nat.dvd_mul_right m n) *
          ψ.changeLevel (Nat.dvd_mul_left n m)) *
            ψ.changeLevel (Nat.dvd_mul_left n m) := (mul_assoc _ _ _).symm
      _ = _ := by rw [hprod, one_mul]
  exact hne (primitiveCharactersEqOfInducedEq hm hn χ ψ hχ hψ heq)

end LambertDigits.Partial

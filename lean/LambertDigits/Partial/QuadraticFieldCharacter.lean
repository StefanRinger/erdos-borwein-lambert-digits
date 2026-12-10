import LambertDigits.Partial.QuadraticCharacterExceptions
import LambertDigits.Partial.QuadraticSplitting
import Mathlib.FieldTheory.Galois.Basic

/-! # The fixed character of an arbitrary quadratic number field

The character is built from the discriminant of an actual integral primitive
minimal polynomial. All bad primes lie below the explicit fixed maximum of
the Jacobi modulus, the conductor exponent, and the field discriminant.
No primitive-character or exact-field-discriminant identification is needed
by the natural-law consumers.
-/

noncomputable section
open Polynomial LambertDigits.Applications.Classical
open scoped NumberField Classical
universe u
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual split-prime character beyond an explicit
finite bound, for supplied integral quadratic minimal-polynomial data.
-/
theorem quadraticFieldCharacterForGenerator
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]
    (θ : 𝓞 K) (b c : ℤ)
    (hform : minpoly ℤ θ = X ^ 2 + C b * X + C c)
    (hΔ : b ^ 2 - 4 * c ≠ 0)
    (hexponent : 0 < RingOfIntegers.exponent θ)
    {p : ℕ} (hp : p.Prime)
    (hlarge : quadraticCharacterExceptionBound K θ (b ^ 2 - 4 * c) < p) :
    p ∈ idealCompletelySplitPrimes K ↔
      quadraticJacobiCharacter (b ^ 2 - 4 * c) hΔ
        (p : ZMod (quadraticJacobiModulus (b ^ 2 - 4 * c))) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcop, hindex, hramified, htwo, hdiscrim⟩ :=
    quadraticCharacterLargePrimeConditions K θ (b ^ 2 - 4 * c) hΔ hexponent hp hlarge
  letI : NeZero (2 : ZMod p) := ⟨htwo⟩
  have hunramified : p ∉ idealRamifiedPrimes K := by
    intro hmem
    exact hramified (Nat.dvd_of_mem_primeFactors hmem)
  rw [completelySplitIffQuadraticLegendre K θ b c hform hindex hunramified hdiscrim,
    quadraticJacobiCharacterPrimeValue (b ^ 2 - 4 * c) hΔ p hcop]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    exact_mod_cast h

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), every actual quadratic number field has fixed positive
modulus and a quadratic character identifying all sufficiently large
completely split primes. The Galois property is derived from degree two.
-/
theorem existsQuadraticFieldCharacter
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2) :
    ∃ (m : ℕ), 0 < m ∧ ∃ χ : DirichletCharacter ℂ m,
      χ.IsQuadratic ∧ ∃ B : ℝ, ∀ p : ℕ, p.Prime → B < (p : ℝ) →
        (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1) := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  obtain ⟨θ, b, c, _hprimitive, hform, hΔ, hexponent⟩ :=
    quadraticExistsMinpolyData K hdegree
  refine ⟨quadraticJacobiModulus (b ^ 2 - 4 * c), quadraticJacobiModulusPositive hΔ,
    quadraticJacobiCharacter (b ^ 2 - 4 * c) hΔ,
    quadraticJacobiCharacterQuadratic (b ^ 2 - 4 * c) hΔ,
    (quadraticCharacterExceptionBound K θ (b ^ 2 - 4 * c) : ℝ), ?_⟩
  intro p hp hlarge
  apply quadraticFieldCharacterForGenerator K θ b c hform hΔ hexponent hp
  exact_mod_cast hlarge

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticFieldCharacterForGenerator
#print axioms LambertDigits.Partial.existsQuadraticFieldCharacter

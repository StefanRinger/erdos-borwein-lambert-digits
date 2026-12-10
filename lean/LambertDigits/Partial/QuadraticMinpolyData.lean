import LambertDigits.Partial.QuadraticPrimitiveGenerator
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith

/-! # The polynomial discriminant of an integral quadratic generator

The discriminant here is that of the chosen integer minimal polynomial.
No identification with the number-field discriminant is needed.
-/

noncomputable section
open Polynomial
open scoped NumberField
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), the actual integer
minimal polynomial of a degree-two integral element has the quadratic form.
-/
theorem integralQuadraticMinpolyForm (θ : 𝓞 K)
    (hdegree : (minpoly ℤ θ).natDegree = 2) :
    ∃ b c : ℤ, minpoly ℤ θ = X ^ 2 + C b * X + C c :=
  Polynomial.isMonicOfDegree_two_iff.mp ⟨hdegree, minpoly.monic θ.isIntegral⟩

/-- Paper: cor:galois-ternary (Corollary G.6), the discriminant of
an actual integral quadratic minimal polynomial is nonzero.
-/
theorem integralQuadraticMinpolyDiscriminantNonzero (θ : 𝓞 K)
    (hdegree : (minpoly ℤ θ).natDegree = 2) {b c : ℤ}
    (hform : minpoly ℤ θ = X ^ 2 + C b * X + C c) :
    b ^ 2 - 4 * c ≠ 0 := by
  have hformQ : minpoly ℚ (θ : K) =
      X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral, hform]
    simp
  have hdegreeQ : (minpoly ℚ (θ : K)).natDegree = 2 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
      (minpoly.monic θ.isIntegral).natDegree_map]
    exact hdegree
  have hirr : Irreducible (minpoly ℚ (θ : K)) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))
  intro hdisc
  have hdiscQ : (b : ℚ) ^ 2 - 4 * (c : ℚ) = 0 := by exact_mod_cast hdisc
  have hroot : (minpoly ℚ (θ : K)).IsRoot (-(b : ℚ) / 2) := by
    rw [Polynomial.IsRoot.def, hformQ]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    nlinarith [hdiscQ]
  exact hirr.not_isRoot_of_natDegree_ne_one (by omega) hroot

/-- Paper: cor:galois-ternary (Corollary G.6), the chosen integral
primitive element supplies a monic quadratic and a nonzero polynomial
discriminant, with only a finite conductor exception.
-/
theorem quadraticExistsMinpolyData (hdegree : Module.finrank ℚ K = 2) :
    ∃ (θ : 𝓞 K) (b c : ℤ),
      Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      minpoly ℤ θ = X ^ 2 + C b * X + C c ∧
      b ^ 2 - 4 * c ≠ 0 ∧
      0 < RingOfIntegers.exponent θ := by
  obtain ⟨θ, hθ, hdeg, hexp⟩ := quadraticExistsIntegralPrimitive K hdegree
  obtain ⟨b, c, hform⟩ := integralQuadraticMinpolyForm K θ hdeg
  exact ⟨θ, b, c, hθ, hform,
    integralQuadraticMinpolyDiscriminantNonzero K θ hdeg hform, hexp⟩

#print axioms integralQuadraticMinpolyForm
#print axioms integralQuadraticMinpolyDiscriminantNonzero
#print axioms quadraticExistsMinpolyData

end LambertDigits.Partial

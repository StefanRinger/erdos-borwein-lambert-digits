import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # The elementary quadratic-root criterion used in the actual split-prime bridge -/

noncomputable section
open Polynomial
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), elementary quadratic
root criterion in a field of characteristic different from two.
-/
theorem quadraticPolynomialRootIffSquare
    {F : Type*} [Field F] [NeZero (2 : F)] (b c : F) :
    (∃ x : F, (X ^ 2 + C b * X + C c).IsRoot x) ↔
      IsSquare (b ^ 2 - 4 * c) := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (1 : F) * (x * x) + b * x + c = 0 := by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, one_mul, pow_two] using hx
    refine ⟨2 * x + b, ?_⟩
    simpa only [discrim, mul_one, one_mul, pow_two] using
      discrim_eq_sq_of_quadratic_eq_zero hx'
  · intro hs
    have hs' : ∃ s : F, discrim (1 : F) b c = s * s := by
      simpa only [IsSquare, discrim, mul_one] using hs
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (one_ne_zero : (1 : F) ≠ 0) hs'
    refine ⟨x, ?_⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, one_mul, pow_two] using hx

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticPolynomialRootIffSquare

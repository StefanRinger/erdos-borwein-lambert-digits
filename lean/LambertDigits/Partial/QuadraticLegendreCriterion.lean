import LambertDigits.Partial.QuadraticPolynomialRoots
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # The root criterion for an integral quadratic in terms of its Legendre symbol -/

noncomputable section
open Polynomial
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the elementary arithmetic part of the quadratic split-prime
criterion, with the original integer discriminant.
-/
theorem quadraticPolynomialRootIffLegendre {p : ℕ} [Fact p.Prime]
    [NeZero (2 : ZMod p)] (b c : ℤ)
    (hdiscrim : ((b ^ 2 - 4 * c : ℤ) : ZMod p) ≠ 0) :
    (∃ x : ZMod p,
      (Polynomial.map (Int.castRingHom (ZMod p))
        (X ^ 2 + C b * X + C c)).IsRoot x) ↔
    legendreSym p (b ^ 2 - 4 * c) = 1 := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
  rw [quadraticPolynomialRootIffSquare]
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using
    (legendreSym.eq_one_iff p hdiscrim).symm

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticPolynomialRootIffLegendre

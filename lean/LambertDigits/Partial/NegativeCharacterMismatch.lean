import LambertDigits.Partial.CharacterCaseDefinitions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions

/-! # Exact mismatch algebra for the negative of a real character

At primes in the active set exactly when chi(p)=1, the half-density
sign is -chi(p). Its mismatch with a real character psi has indicator
(1+chi(p)psi(p))/2. Both characters are induced to one actual product
modulus before any distinction between principal and nonprincipal twists.
-/

noncomputable section
open Filter Finset LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the actual product
character after induction to the common product modulus.
-/
def inducedRealProduct {m q : ℕ} (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ q) : DirichletCharacter ℂ (m * q) :=
  χ.changeLevel (Nat.dvd_mul_right m q) * ψ.changeLevel (Nat.dvd_mul_left q m)

/-- Paper: cor:galois-ternary (Corollary G.6), induced character
values at a prime coprime to both original moduli are unchanged.
-/
theorem inducedRealProductValue {m q p : ℕ} (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ q) (hcop : p.Coprime (m * q)) :
    inducedRealProduct χ ψ (p : ZMod (m * q)) =
      χ (p : ZMod m) * ψ (p : ZMod q) := by
  have hpI : IsCoprime (p : ℤ) ((m * q : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hχ := χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_right m q) hpI
  have hψ := ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_left q m) hpI
  simpa only [inducedRealProduct, MulChar.mul_apply, Int.cast_natCast, hχ, hψ]
    using congrArg₂ (fun a b : ℂ => a * b) hχ hψ

/-- Paper: cor:galois-ternary (Corollary G.6), a real character at
a unit prime has exactly one of the two signs.
-/
theorem realCharacterUnitSigns {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hcop : p.Coprime q) :
    χ (p : ZMod q) = 1 ∨ χ (p : ZMod q) = -1 := by
  have hn : χ (p : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime p q).mpr hcop)
  exact (hχ (p : ZMod q)).resolve_left hn

/-- Paper: cor:galois-ternary (Corollary G.6), the literal
active-versus-minus-set mismatch is exactly the product-sign indicator.
-/
theorem negativeCharacterMismatchIndicator (P : Set ℕ) {m q p : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (hcop : p.Coprime (m * q))
    (hactive : p ∈ P ↔ χ (p : ZMod m) = 1) :
    (if characterMismatch P ψ p then (1 : ℝ) else 0) =
      (1 + (inducedRealProduct χ ψ (p : ZMod (m * q))).re) / 2 := by
  rw [inducedRealProductValue χ ψ hcop]
  rcases realCharacterUnitSigns χ hχ
    (hcop.of_dvd_right (Nat.dvd_mul_right m q)) with hχval | hχval <;>
  rcases realCharacterUnitSigns ψ hψ
    (hcop.of_dvd_right (Nat.dvd_mul_left q m)) with hψval | hψval <;>
  norm_num [characterMismatch, hactive, hχval, hψval]

/-- Paper: cor:galois-ternary (Corollary G.6), the exact weighted
mismatch summand at every actual unit prime.
-/
theorem negativeCharacterMismatchTerm (P : Set ℕ) {m q p : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (hp : p.Prime)
    (hcop : p.Coprime (m * q)) (hactive : p ∈ P ↔ χ (p : ZMod m) = 1) :
    characterMismatchTerm P ψ p =
      ((1 : ℝ) / p + (inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)).re) / 2 := by
  have hid := negativeCharacterMismatchIndicator P χ ψ hχ hψ hcop hactive
  calc
    characterMismatchTerm P ψ p =
        (if characterMismatch P ψ p then (1 : ℝ) else 0) / p := by
      by_cases h : characterMismatch P ψ p <;>
        simp [characterMismatchTerm, hp, h, one_div]
    _ = _ := by rw [hid, Complex.div_natCast_re]; ring

/-- Paper: cor:galois-ternary (Corollary G.6), the complete finite
prime-window mismatch equals one half of full mass plus the actual
induced-product reciprocal character block.
-/
theorem negativeCharacterMismatchFiniteSum (P : Set ℕ) {m q : ℕ}
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hcop : ∀ p ∈ S, p.Coprime (m * q))
    (hactive : ∀ p ∈ S, p ∈ P ↔ χ (p : ZMod m) = 1) :
    (∑ p ∈ S, characterMismatchTerm P ψ p) =
      ((∑ p ∈ S, (1 : ℝ) / p) +
        (∑ p ∈ S, inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)).re) / 2 := by
  calc
    _ = ∑ p ∈ S, ((1 : ℝ) / p +
        (inducedRealProduct χ ψ (p : ZMod (m * q)) / (p : ℂ)).re) / 2 :=
      sum_congr rfl fun p hp =>
        negativeCharacterMismatchTerm P χ ψ hχ hψ (hprime p hp) (hcop p hp) (hactive p hp)
    _ = _ := by rw [← sum_div, sum_add_distrib, Complex.re_sum]

end LambertDigits.Partial

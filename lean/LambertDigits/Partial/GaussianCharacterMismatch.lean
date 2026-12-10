import LambertDigits.Partial.NegativeCharacterMismatchRate
import LambertDigits.Applications.Extensions.GaussianPrimeAlgebra

/-! # The actual Gaussian split primes and the negative-character mismatch

The character is the explicit quadratic character modulo four, transported
to the complex numbers. Its plus primes are exactly the already proved
actual completely split prime set of Q(i).
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology NumberField
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the literal quadratic
character of the Gaussian field, at the actual discriminant modulus four.
-/
def gaussianCharacter : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Paper: cor:galois-ternary (Corollary G.6), complex values of the
Gaussian character are the canonical casts of Mathlib's exact character.
-/
theorem gaussianCharacterApply (n : ℕ) :
    gaussianCharacter (n : ZMod 4) = (ZMod.χ₄ (n : ZMod 4) : ℤ) := rfl

/-- Paper: cor:galois-ternary (Corollary G.6), the Gaussian
character is genuinely real-valued and quadratic.
-/
theorem gaussianCharacterQuadratic : gaussianCharacter.IsQuadratic :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)

/-- Paper: cor:galois-ternary (Corollary G.6), the Gaussian
character is nonprincipal, witnessed at the unit residue three.
-/
theorem gaussianCharacterNonprincipal : gaussianCharacter ≠ 1 := by
  intro h
  have he := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hthree : gaussianCharacter (3 : ZMod 4) = -1 := by
    calc
      gaussianCharacter (3 : ZMod 4) = ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) := rfl
      _ = -1 := by rw [show ZMod.χ₄ (3 : ZMod 4) = -1 from rfl]; norm_num
  rw [hthree] at he
  rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at he
  norm_num at he

/-- Paper: cor:galois-ternary (Corollary G.6), the actual split
prime set of Q(i) is exactly the plus-prime set of its fixed character.
-/
theorem gaussianSplitPrimeCharacter {p : ℕ} (hp : p.Prime) :
    (p ∈ idealCompletelySplitPrimes GaussianNumberField ↔
      gaussianCharacter (p : ZMod 4) = 1) := by
  rw [LambertDigits.Applications.Extensions.gaussianCompletelySplitPrimes]
  change (p.Prime ∧ p % 4 = 1) ↔ _
  rw [gaussianCharacterApply]
  constructor
  · intro hm
    rw [ZMod.χ₄_nat_one_mod_four hm.2]
    norm_num
  · intro h
    refine ⟨hp, ?_⟩
    by_contra hm
    rw [ZMod.χ₄_nat_eq_if_mod_four] at h
    by_cases heven : p % 2 = 0
    · norm_num [heven] at h
    · norm_num [heven, hm] at h

/-- Paper: cor:galois-ternary (Corollary G.6), the actual Gaussian
active set satisfies every fixed logarithmic mismatch threshold used in
Proposition; the two providers are discharged by the existing
right-half-plane logarithmic derivative and block-transfer theorems.
-/
theorem gaussianMismatchDominatesLog
    (hTransferSource : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotientSource : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound) (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, K * Real.log (LambertDigits.Correlation.Interface.lam X) ≤
      LambertDigits.Correlation.Interface.halfMismatch (idealCompletelySplitPrimes GaussianNumberField) A X :=
  negativeCharacterMismatchDominatesLog hTransferSource hQuotientSource
    (idealCompletelySplitPrimes GaussianNumberField) (by norm_num : 0 < (4 : ℕ))
    gaussianCharacter gaussianCharacterQuadratic 0
    (fun p hp _ => gaussianSplitPrimeCharacter hp) A K

end LambertDigits.Partial

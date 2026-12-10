

import LambertDigits.Applications.Extensions.CharacterExcess
import LambertDigits.Applications.Extensions.GaussianMertens

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:res-partial-scope (Remark G.5), the concrete original
half-active character counterexample with its prime Mertens law discharged.
-/
def modFourCharacterData : LambertDigits.NumberFields.Galois.PartiallyActiveData 2 2 :=
  modFourPureData modFourPrimeAbelBoundClosed

/-- Paper: rem:res-partial-scope (Remark G.5), the genuine active
set and density are exactly those stated in the paper.
-/
theorem modFourCharacterActivity :
    modFourCharacterData.factors.P₀ = {p : ℕ | p.Prime ∧ p % 4 = 3} ∧
      modFourCharacterData.factors.κ₀ = 1 / 2 := ⟨rfl, rfl⟩

/-- Paper: rem:res-partial-scope (Remark G.5), actual coefficients,
exponents, unit marks, support density and collision constant.
-/
theorem modFourCharacterOriginalParameters :
    (∀ n : ℕ, modFourCharacterData.factors.coeff n = (4 : ℤ) ^ modFourOmega n) ∧
      (∀ n : ℕ, modFourCharacterData.exponent n = 2 * modFourOmega n) ∧
      (∀ n : ℕ, modFourCharacterData.unitMark n = 1) ∧
      modFourCharacterData.supportDensity = 1 ∧
      modFourCharacterData.collisionConstant 1 1 1 = 1 / 2 :=
  ⟨modFourPureCoefficient modFourPrimeAbelBoundClosed,
    modFourPureExponent modFourPrimeAbelBoundClosed,
    modFourPureUnit modFourPrimeAbelBoundClosed,
    modFourPureSupportDensity modFourPrimeAbelBoundClosed,
    modFourCollisionConstantHalf modFourPrimeAbelBoundClosed 1 (by norm_num)⟩

/-- Paper: rem:res-partial-scope (Remark G.5), every source height
misses the literal residue class three modulo four.
-/
theorem modFourCharacterMissingHeightClass (n : ℕ) :
    modFourCharacterData.height 1 n % 4 ≠ 3 := by
  rw [show modFourCharacterData.height 1 n = modFourHeight n from
    modFourPureHeight modFourPrimeAbelBoundClosed n]
  exact modFourHeightMissingClass n

/-- Paper: rem:res-partial-scope (Remark G.5), exact independence of
window depth for the original positive excess before any limit.
-/
theorem modFourCharacterExcessIndependent (R : ℕ) (hR : 0 < R) (Y : ℝ) :
    modFourCharacterData.paperExcess 1 R Y = modFourCharacterData.paperExcess 1 1 Y :=
  modFourPaperExcessIndependent modFourPrimeAbelBoundClosed R hR Y

/-- Paper: rem:res-partial-scope (Remark G.5), the actual half-active
data violate the vanishing-excess conclusion unconditionally. No limit of
Ex₁ and no explicit positive constant are claimed by the paper or here.
-/
theorem modFourCharacterExcessLiminfPositive :
    (0 : EReal) < Filter.liminf
      (fun Y : ℝ => (modFourCharacterData.paperExcess 1 1 Y : EReal)) atTop :=
  modFourExcessLiminfPositive modFourPrimeAbelBoundClosed

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourCharacterActivity
#print axioms LambertDigits.Applications.Extensions.modFourCharacterOriginalParameters
#print axioms LambertDigits.Applications.Extensions.modFourCharacterMissingHeightClass
#print axioms LambertDigits.Applications.Extensions.modFourCharacterExcessIndependent
#print axioms LambertDigits.Applications.Extensions.modFourCharacterExcessLiminfPositive

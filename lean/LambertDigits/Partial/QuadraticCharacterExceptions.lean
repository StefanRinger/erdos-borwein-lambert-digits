import LambertDigits.Partial.QuadraticMinpolyData
import LambertDigits.Partial.QuadraticJacobiCharacter
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # A fixed finite exception for the quadratic field character

The bound simultaneously excludes primes dividing the Jacobi modulus,
the conductor exponent, and the actual field discriminant. It is an
ordinary natural maximum; its real cast is used by the analytical heads.
-/

noncomputable section
open scoped NumberField
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), an explicit fixed arithmetic exception bound.
-/
def quadraticCharacterExceptionBound (θ : 𝓞 K) (Δ : ℤ) : ℕ :=
  max (quadraticJacobiModulus Δ)
    (max (RingOfIntegers.exponent θ) (NumberField.discr K).natAbs)

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), every prime beyond the fixed maximum satisfies all
arithmetic side conditions of the actual split-prime criterion.
-/
theorem quadraticCharacterLargePrimeConditions
    (θ : 𝓞 K) (Δ : ℤ) (hΔ : Δ ≠ 0)
    (hexponent : 0 < RingOfIntegers.exponent θ)
    {p : ℕ} (hp : p.Prime)
    (hlarge : quadraticCharacterExceptionBound K θ Δ < p) :
    Nat.Coprime p (quadraticJacobiModulus Δ) ∧
      ¬ p ∣ RingOfIntegers.exponent θ ∧
      ¬ p ∣ (NumberField.discr K).natAbs ∧
      (2 : ZMod p) ≠ 0 ∧ (Δ : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmod : quadraticJacobiModulus Δ < p :=
    lt_of_le_of_lt (le_max_left _ _) hlarge
  have hexp : RingOfIntegers.exponent θ < p :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlarge
  have hdisc : (NumberField.discr K).natAbs < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlarge
  have hcop : Nat.Coprime p (quadraticJacobiModulus Δ) :=
    (hp.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt (quadraticJacobiModulusPositive hΔ) hmod)
  have hindex : ¬ p ∣ RingOfIntegers.exponent θ :=
    Nat.not_dvd_of_pos_of_lt hexponent hexp
  have hramified : ¬ p ∣ (NumberField.discr K).natAbs :=
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hdisc
  have habs : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hpTwo : 2 < p := by
    unfold quadraticJacobiModulus at hmod
    omega
  have htwo : (2 : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hpTwo)
  exact ⟨hcop, hindex, hramified, htwo,
    quadraticJacobiPrimeDiscriminantNonzero p hcop⟩

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticCharacterLargePrimeConditions

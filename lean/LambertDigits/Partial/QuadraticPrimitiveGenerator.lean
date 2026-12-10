import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Algebraic.Integral

/-! # Integral primitive generators and the finite Kummer-Dedekind exception

The derivative comparison follows the existing Mathlib proof of
`conductor_mul_differentIdeal`; no ideal basis is assumed.
-/

noncomputable section
open Polynomial
open scoped NumberField
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), an integral primitive
number-field generator without a monogenic ring-of-integers assumption.
-/
theorem numberFieldExistsIntegralPrimitive :
    ∃ θ : 𝓞 K, Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hb : IsAlgebraic ℚ b.gen := b.isIntegral_gen.isAlgebraic
  have hbZ : IsAlgebraic ℤ b.gen :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hb
  obtain ⟨a, ha, hai⟩ := hbZ.exists_integral_multiple
  let θ : 𝓞 K := ⟨a • b.gen, hai⟩
  refine ⟨θ, ?_⟩
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hθ : (θ : K) ∈ Algebra.adjoin ℚ {(θ : K)} :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hx : b.gen ∈ Algebra.adjoin ℚ {(θ : K)} := by
    have hh := (Algebra.adjoin ℚ {(θ : K)}).smul_mem hθ ((a : ℚ)⁻¹)
    change (a : ℚ)⁻¹ • (a • b.gen) ∈ _ at hh
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ haQ, one_smul] at hh
    exact hh
  apply top_unique
  rw [← b.adjoin_gen_eq_top]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)

/-- Paper: cor:galois-ternary (Corollary G.6), the integer minimal
polynomial of a primitive integral generator has the full field degree.
-/
theorem integralPrimitiveMinpolyDegree (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  let b := PowerBasis.ofAdjoinEqTop
    (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)) hθ
  have hb := b.finrank
  change Module.finrank ℚ K = (minpoly ℚ (θ : K)).natDegree at hb
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
    (minpoly.monic θ.isIntegral).natDegree_map] at hb
  exact hb.symm

/-- Paper: cor:galois-ternary (Corollary G.6), a primitive integral
generator has nonzero conductor, by the separable derivative formula.
-/
theorem integralPrimitiveConductorNeBot (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    conductor ℤ θ ≠ ⊥ := by
  have hne : aeval (algebraMap (𝓞 K) K θ)
      (derivative (minpoly ℚ (algebraMap (𝓞 K) K θ))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ _).aeval_derivative_ne_zero
      (minpoly.aeval _ _)
  have hmap : algebraMap (𝓞 K) K
      (aeval θ (derivative (minpoly ℤ θ))) ≠ 0 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
      derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply] at hne
  have hval : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    intro h
    apply hmap
    rw [h, map_zero]
  intro hc
  have heq := conductor_mul_differentIdeal ℤ ℚ K θ hθ
  apply hval
  apply Ideal.span_singleton_eq_bot.mp
  simpa [hc] using heq.symm

/-- Paper: cor:galois-ternary (Corollary G.6), only finitely many
rational primes divide the Kummer-Dedekind exponent of this generator.
-/
theorem integralPrimitiveExponentPositive (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    0 < RingOfIntegers.exponent θ := by
  apply Nat.pos_of_ne_zero
  change Ideal.absNorm (Ideal.under ℤ (conductor ℤ θ)) ≠ 0
  intro h
  exact integralPrimitiveConductorNeBot K θ hθ
    (Ideal.eq_bot_of_under_eq_bot (Ideal.absNorm_eq_zero_iff.mp h))

/-- Paper: cor:galois-ternary (Corollary G.6), integral degree-two
primitive data and their positive finite Kummer-Dedekind exception.
-/
theorem quadraticExistsIntegralPrimitive (hdegree : Module.finrank ℚ K = 2) :
    ∃ θ : 𝓞 K, Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
      (minpoly ℤ θ).natDegree = 2 ∧
      0 < RingOfIntegers.exponent θ := by
  obtain ⟨θ, hθ⟩ := numberFieldExistsIntegralPrimitive K
  exact ⟨θ, hθ, (integralPrimitiveMinpolyDegree K θ hθ).trans hdegree,
    integralPrimitiveExponentPositive K θ hθ⟩

#print axioms numberFieldExistsIntegralPrimitive
#print axioms integralPrimitiveMinpolyDegree
#print axioms integralPrimitiveConductorNeBot
#print axioms integralPrimitiveExponentPositive
#print axioms quadraticExistsIntegralPrimitive

end LambertDigits.Partial

import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Integral primitive elements with a nonzero order exponent

a rational primitive element can be multiplied by
a nonzero integer to make it integral. Its power-basis discriminant is a
nonzero integer in the order conductor. Consequently the exceptional
prime divisors of the order exponent form a genuine finite set.
-/

noncomputable section
open Algebra NumberField IntermediateField
open scoped NumberField Classical
universe u

namespace LambertDigits.NumberFields.Ideals

variable (K : Type u) [Field K] [NumberField K]

/-- Every number field has an integral generator of a rational power basis. -/
theorem exists_integral_primitive_powerBasis :
    ∃ (θ : 𝓞 K) (B : PowerBasis ℚ K), B.gen = (θ : K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨m, hm, hint⟩ := exists_integral_multiples ℤ ℚ ({α} : Finset K)
  let θ : 𝓞 K := ⟨m • α, hint α (by simp)⟩
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hθ : ℚ⟮(θ : K)⟯ = ⊤ := by
    have hmul := IntermediateField.adjoin_simple_mul_algebraMap α (m : ℚ) hmQ
    have heq : ℚ⟮m • α⟯ = ℚ⟮α⟯ := by
      simpa only [Algebra.smul_def, map_intCast, algebraMap_int_eq, Int.coe_castRingHom, mul_comm] using hmul
    exact heq.trans hα
  let B := PowerBasis.ofAdjoinSimpleEqTop
    (Algebra.IsSeparable.isIntegral ℚ (θ : K)) hθ
  exact ⟨θ, B, PowerBasis.ofAdjoinSimpleEqTop_gen _ _⟩

/-- Membership in the integral order is reflected by the injective embedding into the field. -/
theorem integerAdjoin_mem_iff (θ z : 𝓞 K) :
    z ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) ↔
      (z : K) ∈ Algebra.adjoin ℤ ({(θ : K)} : Set K) := by
  let f : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hmap : (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).map f =
      Algebra.adjoin ℤ ({(θ : K)} : Set K) := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  rw [← hmap]
  constructor
  · intro hz
    exact Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩
  · intro hz
    obtain ⟨w, hw, heq⟩ := Subalgebra.mem_map.mp hz
    have hwz : w = z := RingOfIntegers.coe_injective heq
    simpa only [hwz] using hw

/-- A primitive integral order contains a nonzero integer multiple of every algebraic integer. -/
theorem exists_nonzero_integer_in_conductor (θ : 𝓞 K) (B : PowerBasis ℚ K)
    (hgen : B.gen = (θ : K)) :
    ∃ m : ℤ, m ≠ 0 ∧ algebraMap ℤ (𝓞 K) m ∈ conductor ℤ θ := by
  have hint : IsIntegral ℤ B.gen := by
    rw [hgen]
    exact θ.isIntegral_coe
  have hdint : IsIntegral ℤ (Algebra.discr ℚ B.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [B.basis_eq_pow]
    exact hint.pow _
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  have hm0 : m ≠ 0 := by
    intro hz
    apply Algebra.discr_not_zero_of_basis ℚ B.basis
    rw [← hm, hz, map_zero]
  refine ⟨m, hm0, mem_conductor_iff.mpr ?_⟩
  intro z
  apply (integerAdjoin_mem_iff K θ (algebraMap ℤ (𝓞 K) m * z)).mpr
  have hz := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint z.isIntegral_coe
  rw [hgen] at hz
  change algebraMap ℤ K m * (z : K) ∈ Algebra.adjoin ℤ ({(θ : K)} : Set K)
  rw [IsScalarTower.algebraMap_apply ℤ ℚ K m, hm]
  simpa only [Algebra.smul_def] using hz

/-- The conductor exponent of an integral primitive element is nonzero. -/
theorem integralPrimitive_exponent_ne_zero (θ : 𝓞 K) (B : PowerBasis ℚ K)
    (hgen : B.gen = (θ : K)) : RingOfIntegers.exponent θ ≠ 0 := by
  obtain ⟨m, hm, hmem⟩ := exists_nonzero_integer_in_conductor K θ B hgen
  have hunder : m ∈ Ideal.under ℤ (conductor ℤ θ) := hmem
  have hbot : Ideal.under ℤ (conductor ℤ θ) ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at hunder
    exact hm hunder
  exact Ideal.absNorm_eq_zero_iff.not.mpr hbot

/-- An actual integral primitive generator, its rational power basis, and finite-exception witness. -/
structure IntegralPrimitiveData where
  θ : 𝓞 K
  powerBasis : PowerBasis ℚ K
  gen_eq : powerBasis.gen = (θ : K)
  exponent_ne_zero : RingOfIntegers.exponent θ ≠ 0

/-- A canonical choice of the proved integral primitive datum. -/
def integralPrimitiveData : IntegralPrimitiveData K := by
  let hex := exists_integral_primitive_powerBasis K
  let θ := hex.choose
  let B := hex.choose_spec.choose
  have hB : B.gen = (θ : K) := hex.choose_spec.choose_spec
  exact ⟨θ, B, hB, integralPrimitive_exponent_ne_zero K θ B hB⟩

namespace IntegralPrimitiveData

variable {K} (d : IntegralPrimitiveData K)

/-- The integral minimal polynomial maps to the generating rational minimal polynomial. -/
theorem minpoly_map :
    (minpoly ℤ d.θ).map (algebraMap ℤ ℚ) = minpoly ℚ d.powerBasis.gen := by
  rw [d.gen_eq]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K d.θ.isIntegral).symm

end IntegralPrimitiveData
end LambertDigits.NumberFields.Ideals

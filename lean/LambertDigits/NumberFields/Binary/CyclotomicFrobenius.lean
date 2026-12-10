import LambertDigits.NumberFields.Binary.QuadraticCharacterField
import LambertDigits.NumberFields.Ideals.PrimeFrobenius
import LambertDigits.NumberFields.Ideals.IntegralRoots

/-! # The actual cyclotomic Frobenius evaluates a Dirichlet character

Reduction of the distinct roots of `X^q - 1` is injective at primes not
dividing `q`. Therefore the arithmetic Frobenius sends the chosen
primitive root to its `p`th power, and the transported character takes
the literal value `χ(p)`.
-/

noncomputable section
open Polynomial NumberField LambertDigits.Applications.Classical LambertDigits.NumberFields.Ideals
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace LambertDigits.NumberFields.Binary

attribute [local instance] Ideal.Quotient.field

variable (q : ℕ) [NeZero q]

/-- the actual arithmetic Frobenius in a cyclotomic
field is the `p`th-power automorphism, away from divisors of the modulus.
-/
theorem cyclotomic_primeFrobenius_zeta {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (Q : IdealPrimesAbove (CyclotomicField q ℚ) p) :
    primeFrobenius (CyclotomicField q ℚ) hp Q
      (IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)) =
      IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ) ^ p := by
  let L := CyclotomicField q ℚ
  letI : Fact p.Prime := ⟨hp⟩
  letI : Q.1.IsMaximal := (inferInstance : Q.1.IsPrime).isMaximal (idealPrime_ne_bot L hp Q)
  letI : CharP ((𝓞 L) ⧸ Q.1) p := rationalPrime_residue_charP Q.1 p
  let ζ := IsCyclotomicExtension.zeta q ℚ L
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ L
  let f : ℤ[X] := X ^ q - 1
  have hf : f.Monic := monic_X_pow_sub_one (NeZero.ne q)
  let z : 𝓞 L := ⟨ζ, ⟨f, hf, by simp [f, ζ, hζ.pow_eq_one]⟩⟩
  have hz : z ^ q = 1 := by
    apply RingOfIntegers.ext
    exact hζ.pow_eq_one
  have hsplit : (f.map (algebraMap ℤ (𝓞 L))).Splits := by
    apply splits_in_ringOfIntegers L f hf
    simpa only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using
      IsCyclotomicExtension.splits_X_pow_sub_one ℚ L (Set.mem_singleton q)
  have hsep : (f.map (algebraMap ℤ ((𝓞 L) ⧸ Q.1))).Separable := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    simpa only [C_1] using
      (separable_X_pow_sub_C' p q (1 : (𝓞 L) ⧸ Q.1) hpq one_ne_zero)
  let σ := primeFrobenius L hp Q
  have hx : σ • z ∈ f.rootSet (𝓞 L) := by
    apply hf.mem_rootSet.mpr
    have hpow : (σ • z) ^ q = 1 := by rw [← smul_pow', hz, smul_one]
    simpa [f] using sub_eq_zero.mpr hpow
  have hy : z ^ p ∈ f.rootSet (𝓞 L) := by
    apply hf.mem_rootSet.mpr
    have hpow : (z ^ p) ^ q = 1 := by rw [← pow_mul, Nat.mul_comm p q, pow_mul, hz, one_pow]
    simpa [f] using sub_eq_zero.mpr hpow
  let π := Ideal.Quotient.mkₐ ℤ Q.1
  have hred : mapRoot f hf π ⟨σ • z, hx⟩ = mapRoot f hf π ⟨z ^ p, hy⟩ := by
    apply Subtype.ext
    change π (σ • z) = π (z ^ p)
    rw [map_pow]
    have h := AlgHom.IsArithFrobAt.mk_apply (primeFrobenius_isArithFrobAt L hp Q) z
    rw [rationalPrime_residue_card Q.1 p] at h
    exact h
  have he := mapRoot_injective_of_separable f hf π hsplit hsep hred
  have he' : σ • z = z ^ p := congrArg Subtype.val he
  exact congrArg (fun x : 𝓞 L => (x : L)) he'

/-- The cyclotomic Galois power is literally the residue class of `p`. -/
theorem cyclotomic_primeFrobenius_power {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (Q : IdealPrimesAbove (CyclotomicField q ℚ) p) :
    (IsCyclotomicExtension.autEquivPow (CyclotomicField q ℚ)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
      (primeFrobenius (CyclotomicField q ℚ) hp Q) : ZMod q) = p := by
  let L := CyclotomicField q ℚ
  let ζ := IsCyclotomicExtension.zeta q ℚ L
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ L
  let e := IsCyclotomicExtension.autEquivPow L
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
  let σ := primeFrobenius L hp Q
  have hpow : ζ ^ (e σ : ZMod q).val = ζ ^ p :=
    (hζ.autToPow_spec ℚ σ).trans (cyclotomic_primeFrobenius_zeta q hp hpq Q)
  have hmod : ζ ^ (p % q) = ζ ^ p := by
    have ho : orderOf ζ = q := hζ.eq_orderOf.symm
    simpa only [ho] using pow_mod_orderOf ζ p
  have hval : (e σ : ZMod q).val = p % q :=
    hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt p (NeZero.pos q)) (hpow.trans hmod.symm)
  exact ZMod.val_injective q (hval.trans (ZMod.val_natCast q p).symm)

/-- the actual Galois character at the common
arithmetic Frobenius evaluates to the original Dirichlet value.
-/
theorem quadraticCharacterAut_primeFrobenius (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (Q : IdealPrimesAbove (CyclotomicField q ℚ) p) :
    (quadraticCharacterAut q χ (primeFrobenius (CyclotomicField q ℚ) hp Q) : ℂ) = χ p := by
  change χ ((IsCyclotomicExtension.autEquivPow (CyclotomicField q ℚ)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q)))
    (primeFrobenius (CyclotomicField q ℚ) hp Q) : ZMod q) = χ p
  rw [cyclotomic_primeFrobenius_power q hp hpq Q]

/-- The constructed quadratic field is fixed by the actual Frobenius
precisely when the original Dirichlet character is positive at the prime. -/
theorem quadraticCharacterField_primeFrobenius_fixing_iff (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (Q : IdealPrimesAbove (CyclotomicField q ℚ) p) :
    primeFrobenius (CyclotomicField q ℚ) hp Q ∈
      (quadraticCharacterField q χ).fixingSubgroup ↔ χ p = 1 := by
  rw [quadraticCharacterField_fixing_iff, quadraticCharacterAut_primeFrobenius q χ hp hpq Q]

#print axioms cyclotomic_primeFrobenius_zeta
#print axioms quadraticCharacterAut_primeFrobenius
#print axioms quadraticCharacterField_primeFrobenius_fixing_iff
end LambertDigits.NumberFields.Binary

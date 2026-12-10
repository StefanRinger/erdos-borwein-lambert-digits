import LambertDigits.NumberFields.Ideals.PrimeFieldHoms
import LambertDigits.Applications.Classical.IdealsArithmetic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Prime-field homomorphisms and actual ideals of prime norm

Correction  a homomorphism from the full ring of integers to the
prime field is surjective, and its kernel has norm `p`. Conversely every
ideal of norm `p` has quotient canonically isomorphic to that prime field.
This gives an exact count without a primitive-element index condition.
-/

noncomputable section
open NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical
universe u

namespace LambertDigits.NumberFields.Ideals

attribute [local instance] Ideal.Quotient.field

variable (K : Type u) [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The kernel of a prime-field homomorphism is an actual nonzero ideal of norm `p`. -/
def primeFieldHomKernel (φ : 𝓞 K →ₐ[ℤ] ZMod p) : IdealNormFiber K p := by
  let P := RingHom.ker φ.toRingHom
  have hnorm : P.absNorm = p := by
    calc
      P.absNorm = Nat.card ((𝓞 K) ⧸ P) := rfl
      _ = Nat.card (ZMod p) := Nat.card_congr
        (RingHom.quotientKerEquivOfSurjective
          (ZMod.ringHom_surjective φ.toRingHom)).toEquiv
      _ = p := Nat.card_zmod p
  have hne : P ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.absNorm_bot] at hnorm
    exact (Fact.out : p.Prime).ne_zero hnorm.symm
  exact ⟨⟨P, hne⟩, hnorm⟩

@[simp] theorem primeFieldHomKernel_ideal (φ : 𝓞 K →ₐ[ℤ] ZMod p) :
    (primeFieldHomKernel K φ).val.val = RingHom.ker φ.toRingHom := rfl

/-- A homomorphism to a prime field is determined by its kernel. -/
theorem primeFieldHomKernel_injective :
    Function.Injective (primeFieldHomKernel (p := p) K) := by
  intro φ ψ h
  have hker : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom :=
    congrArg (fun I : IdealNormFiber K p => I.val.val) h
  ext x
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (φ x)
  have hx : x - (m : 𝓞 K) ∈ RingHom.ker φ.toRingHom := by
    change φ (x - (m : 𝓞 K)) = 0
    rw [map_sub, map_intCast, hm, sub_self]
  rw [hker] at hx
  have hψ : ψ x = (m : ZMod p) := by
    change ψ (x - (m : 𝓞 K)) = 0 at hx
    simpa only [map_sub, map_intCast, sub_eq_zero] using hx
  exact hm.symm.trans hψ.symm

/-- Every actual ideal of norm `p` is the kernel of a prime-field homomorphism. -/
theorem primeFieldHomKernel_surjective :
    Function.Surjective (primeFieldHomKernel (p := p) K) := by
  intro I
  let P := I.val.val
  have hnorm : P.absNorm = p := I.property
  letI : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hnorm]
    exact (Nat.irreducible_iff_nat_prime p).2 (Fact.out : p.Prime))
  letI : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal I.val.property
  letI : Finite ((𝓞 K) ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff P).mp (hnorm ▸ (Fact.out : p.Prime).ne_zero)
  letI : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card ((𝓞 K) ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hnorm
  letI : CharP ((𝓞 K) ⧸ P) p := charP_of_card_eq_prime hcard
  let j := primeFieldInclusion (p := p) ((𝓞 K) ⧸ P)
  have hbij : Function.Bijective j := by
    apply j.injective.bijective_of_nat_card_le
    rw [Nat.card_zmod p, Nat.card_eq_fintype_card, hcard]
  let e := AlgEquiv.ofBijective j hbij
  let φ : 𝓞 K →ₐ[ℤ] ZMod p := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ P)
  refine ⟨φ, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change RingHom.ker φ.toRingHom = P
  ext x
  change e.symm (Ideal.Quotient.mkₐ ℤ P x) = 0 ↔ x ∈ P
  rw [map_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Correction  the literal prime-field homomorphism/prime-norm-ideal bijection.
-/
def primeFieldHomsEquivIdeals : (𝓞 K →ₐ[ℤ] ZMod p) ≃ IdealNormFiber K p :=
  Equiv.ofBijective (primeFieldHomKernel K)
    ⟨primeFieldHomKernel_injective K, primeFieldHomKernel_surjective K⟩

/-- Correction  the actual ideal count equals the prime-field homomorphism count.
-/
theorem idealNormCount_prime_eq_integerHoms :
    idealNormCount K p = Nat.card (𝓞 K →ₐ[ℤ] ZMod p) :=
  (Nat.card_congr (primeFieldHomsEquivIdeals (p := p) K)).symm

end LambertDigits.NumberFields.Ideals

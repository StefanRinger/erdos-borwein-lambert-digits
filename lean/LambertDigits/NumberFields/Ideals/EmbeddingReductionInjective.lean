import LambertDigits.NumberFields.Ideals.UnramifiedReduction
import LambertDigits.NumberFields.Ideals.EmbeddingReduction
import LambertDigits.NumberFields.Ideals.PrimeFrobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # Reduction of embeddings at every unramified rational prime

No index of a primitive order occurs.
The whole ring of integers is unramified at each prime above a rational
prime not dividing the field discriminant. Its distinct embeddings
therefore remain distinct after reduction in any common ambient field.
-/

noncomputable section
open NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]

/-- Reducing integral restrictions
of rational embeddings is injective at every prime unramified in `K`,
including primes dividing the index of a chosen primitive order.
-/
theorem reduceEmbedding_injective_of_not_dvd_discr
    {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p)
    (hdiscr : ¬ (p : ℤ) ∣ discr K) :
    Function.Injective
      (reduceEmbedding (K := K) (Ideal.Quotient.mkₐ ℤ Q.1)) := by
  intro φ ψ hred
  let f : 𝓞 K →ₐ[ℤ] 𝓞 L := (φ.restrictScalars ℤ).mapIntegralClosure
  let g : 𝓞 K →ₐ[ℤ] 𝓞 L := (ψ.restrictScalars ℤ).mapIntegralClosure
  have hunram := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hdiscr
  letI : Algebra.IsUnramifiedAt ℤ (Q.1.comap f) :=
    hunram (Q.1.comap f) inferInstance inferInstance
  have hfg : f = g :=
    algHom_eq_of_unramified_reduction f g Q.1 fun x => AlgHom.congr_fun hred x
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  exact congrArg (fun z : 𝓞 L => (z : L)) (AlgHom.congr_fun hfg x)

/-- The complete reduction equivalence outside the field discriminant. -/
def embeddingsReductionEquivOfNotDvdDiscr
    [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L]
    {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p)
    (hdiscr : ¬ (p : ℤ) ∣ discr K) :
    (K →ₐ[ℚ] L) ≃ (𝓞 K →ₐ[ℤ] ((𝓞 L) ⧸ Q.1)) :=
  embeddingsReductionEquiv (Ideal.Quotient.mkₐ ℤ Q.1)
    (reduceEmbedding_injective_of_not_dvd_discr K L hp Q hdiscr)

end LambertDigits.NumberFields.Ideals

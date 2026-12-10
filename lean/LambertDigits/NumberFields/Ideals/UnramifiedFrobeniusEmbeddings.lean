import LambertDigits.NumberFields.Ideals.EmbeddingReductionInjective
import LambertDigits.NumberFields.Ideals.PrimeFieldHoms

/-! # Frobenius fixes exactly the prime-field integral embeddings

This equivalence uses the full ring
of integers and is valid at every rational prime outside the field
discriminant, even if a chosen primitive order has index divisible by it.
-/

noncomputable section
open NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

attribute [local instance] Ideal.Quotient.field

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [Normal ℚ L]

/-- The fixed embeddings of the
actual arithmetic Frobenius correspond to integral homomorphisms into
the prime field, without a primitive-order index condition.
-/
def fixedEmbeddingsEquivPrimeFieldHoms
    {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p)
    (σ : L ≃ₐ[ℚ] L) (hσ : IsArithFrobAt ℤ σ Q.1)
    (hdiscr : ¬ (p : ℤ) ∣ discr K) :
    {φ : K →ₐ[ℚ] L // σ • φ = φ} ≃ (𝓞 K →ₐ[ℤ] ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Q.1.IsMaximal := (inferInstance : Q.1.IsPrime).isMaximal
    (idealPrime_ne_bot L hp Q)
  letI : CharP ((𝓞 L) ⧸ Q.1) p := rationalPrime_residue_charP Q.1 p
  let e := embeddingsReductionEquivOfNotDvdDiscr K L hp Q hdiscr
  have hF (φ : K →ₐ[ℚ] L) (x : 𝓞 K) :
      e (σ • φ) x = (e φ x) ^ p := by
    have h := AlgHom.IsArithFrobAt.mk_apply hσ
      ((φ.restrictScalars ℤ).mapIntegralClosure x)
    rw [rationalPrime_residue_card Q.1 p] at h
    exact h
  have he (φ : K →ₐ[ℚ] L) :
      σ • φ = φ ↔ ∀ x : 𝓞 K, (e φ x) ^ p = e φ x := by
    constructor
    · intro hφ x
      rw [← hF]
      exact congrArg (fun ψ : K →ₐ[ℚ] L => e ψ x) hφ
    · intro hφ
      apply e.injective
      ext x
      rw [hF]
      exact hφ x
  exact (e.subtypeEquiv he).trans
    (primeFieldHomsEquiv (𝓞 K) ((𝓞 L) ⧸ Q.1)).symm

/-- The exact fixed-embedding count at every prime unramified in the source field. -/
theorem fixedEmbeddings_card_eq_integerHoms
    {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p)
    (σ : L ≃ₐ[ℚ] L) (hσ : IsArithFrobAt ℤ σ Q.1)
    (hdiscr : ¬ (p : ℤ) ∣ discr K) :
    Nat.card {φ : K →ₐ[ℚ] L // σ • φ = φ} =
      Nat.card (𝓞 K →ₐ[ℤ] ZMod p) :=
  Nat.card_congr (fixedEmbeddingsEquivPrimeFieldHoms K L hp Q σ hσ hdiscr)

end LambertDigits.NumberFields.Ideals

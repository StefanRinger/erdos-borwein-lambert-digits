import LambertDigits.NumberFields.Ideals.FrobeniusRoots
import LambertDigits.Applications.Classical.IdealsPrimeWeights
import Mathlib.RingTheory.IsGaloisGroup.Basic

/-! # Actual arithmetic Frobenius elements in a number field

a prime of the common Galois field supplies one
arithmetic Frobenius, shared by every intermediate-field counting formula.
-/

noncomputable section
open NumberField LambertDigits.Applications.Classical
open scoped NumberField Classical

namespace LambertDigits.NumberFields.Ideals

section Residue

variable {S : Type*} [CommRing S] (Q : Ideal S) (p : ℕ)
  [Q.LiesOver (Ideal.span {(p : ℤ)})]

theorem rationalPrime_residue_card : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  rw [← Ideal.over_def Q (Ideal.span {(p : ℤ)})]
  exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)

/-- The residue characteristic follows from the actual contraction to `(p)`. -/
def rationalPrime_residue_charP : CharP (S ⧸ Q) p where
  cast_eq_zero_iff n := by
    change Ideal.Quotient.mk Q (n : S) = 0 ↔ p ∣ n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h : (n : ℤ) ∈ Q.under ℤ ↔ p ∣ n := by
      rw [← Ideal.over_def Q (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]
      exact Int.natCast_dvd_natCast
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h

end Residue

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

/-- The Galois action on the actual ring of integers has fixed ring `ℤ`. -/
theorem integers_isGaloisGroup : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L

/-- A chosen actual arithmetic Frobenius at a prime of the common Galois field. -/
def primeFrobenius {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p) : L ≃ₐ[ℚ] L := by
  letI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := integers_isGaloisGroup L
  letI : Finite ((𝓞 L) ⧸ Q.1) :=
    Ring.HasFiniteQuotients.finiteQuotient (idealPrime_ne_bot L hp Q)
  exact arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q.1

theorem primeFrobenius_isArithFrobAt {p : ℕ} (hp : p.Prime) (Q : IdealPrimesAbove L p) :
    IsArithFrobAt ℤ (primeFrobenius L hp Q) Q.1 := by
  letI : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := integers_isGaloisGroup L
  letI : Finite ((𝓞 L) ⧸ Q.1) :=
    Ring.HasFiniteQuotients.finiteQuotient (idealPrime_ne_bot L hp Q)
  exact IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q.1

end LambertDigits.NumberFields.Ideals

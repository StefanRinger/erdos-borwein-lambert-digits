import LambertDigits.Partial.GaussianIdealLocal
import LambertDigits.Partial.GaussianModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The exact local valuation tests for the Gaussian unit one

These are tests of the literal ideal-divisor coefficient. In particular,
the ramified prime two is retained, and the two inert valuation branches
are both present.
-/

noncomputable section
open Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField
namespace LambertDigits.Partial

private theorem ordComplThreeEqOneIff (n : ℕ) :
    ordCompl[3] n = 1 ↔ ∃ k : ℕ, n = 3 ^ k := by
  constructor
  · intro hn
    refine ⟨n.factorization 3, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self n 3
    change 3 ^ n.factorization 3 * ordCompl[3] n = n at h
    simpa only [hn, mul_one] using h.symm
  · rintro ⟨k, rfl⟩
    exact Nat.ordCompl_self_pow (by decide : Nat.Prime 3)

private theorem factorOfTwiceThreePow {a k : ℕ} (ha : ¬3 ∣ a)
    (hd : a ∣ 2 * 3 ^ k) : a ≤ 2 := by
  have hc : Nat.Coprime a (3 ^ k) :=
    Nat.Prime.coprime_pow_of_not_dvd (by decide : Nat.Prime 3) ha
  exact Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) (hc.dvd_of_dvd_mul_right hd)

private theorem triangleThreePowerIff (v : ℕ) :
    (∃ k : ℕ, (v + 2).choose 2 = 3 ^ k) ↔ v ≤ 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have heq : (v + 2) * (v + 1) = 2 * 3 ^ k := by
      have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one (v + 2))
      rw [← Nat.choose_two_right, hk] at h
      simpa only [show v + 2 - 1 = v + 1 by omega] using h.symm
    have hd₁ : v + 1 ∣ 2 * 3 ^ k := by
      rw [← heq]
      exact dvd_mul_left _ _
    have hd₂ : v + 2 ∣ 2 * 3 ^ k := by
      rw [← heq]
      exact dvd_mul_right _ _
    by_cases h₁ : 3 ∣ v + 1
    · have h₂ : ¬3 ∣ v + 2 := by omega
      have := factorOfTwiceThreePow h₂ hd₂
      omega
    · have := factorOfTwiceThreePow h₁ hd₁
      omega
  · intro hv
    interval_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the ramified valuation test for the actual unit one.
-/
theorem gaussianUnitOneTwoPow (v : ℕ) :
    ordCompl[3] (idealDivisorCount GaussianNumberField (2 ^ v)) = 1 ↔
      ∃ k : ℕ, v = 3 ^ k - 1 := by
  rw [gaussianIdealDivisorCountTwoPow, ordComplThreeEqOneIff]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · omega
  · have := Nat.one_le_pow k 3 (by decide : 0 < (3 : ℕ))
    omega

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
at a split prime the actual unit is one exactly at valuations zero and one.
-/
theorem gaussianUnitOneSplitPow {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 1) (v : ℕ) :
    ordCompl[3] (idealDivisorCount GaussianNumberField (p ^ v)) = 1 ↔ v ≤ 1 := by
  rw [gaussianIdealDivisorCountSplitPow hp hmod, ordComplThreeEqOneIff,
    triangleThreePowerIff]

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
both exact inert valuation branches produce the actual unit one.
-/
theorem gaussianUnitOneInertPow {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (v : ℕ) :
    ordCompl[3] (idealDivisorCount GaussianNumberField (p ^ v)) = 1 ↔
      ∃ k : ℕ, v = 2 * (3 ^ k - 1) ∨ v = 2 * (3 ^ k - 1) + 1 := by
  rw [gaussianIdealDivisorCountInertPow hp hmod, ordComplThreeEqOneIff]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · have := Nat.mod_lt v (by decide : 0 < (2 : ℕ))
    have := Nat.div_add_mod v 2
    omega
  · have := Nat.one_le_pow k 3 (by decide : 0 < (3 : ℕ))
    omega

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the complete local test used by the finite CRT product.
-/
def gaussianUnitExponentAllowed (p v : ℕ) : Prop :=
  if p = 2 then ∃ k : ℕ, v = 3 ^ k - 1
  else if p % 4 = 1 then v ≤ 1
  else ∃ k : ℕ, v = 2 * (3 ^ k - 1) ∨ v = 2 * (3 ^ k - 1) + 1

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the CRT test agrees with the literal local prime-free ideal coefficient.
-/
theorem gaussianUnitExponentAllowedIff {p : ℕ} (hp : p.Prime) (v : ℕ) :
    gaussianUnitExponentAllowed p v ↔
      ordCompl[3] (idealDivisorCount GaussianNumberField (p ^ v)) = 1 := by
  by_cases hp2 : p = 2
  · subst p
    simpa only [gaussianUnitExponentAllowed, ite_true] using
      (gaussianUnitOneTwoPow v).symm
  · by_cases hp1 : p % 4 = 1
    · simpa only [gaussianUnitExponentAllowed, if_neg hp2, if_pos hp1] using
        (gaussianUnitOneSplitPow hp hp1 v).symm
    · have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      have hmod : p % 4 = 3 := by omega
      simpa only [gaussianUnitExponentAllowed, if_neg hp2, if_neg hp1] using
        (gaussianUnitOneInertPow hp hmod v).symm

private theorem ordComplThreeProd {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ordCompl[3] (∏ i ∈ S, f i) = ∏ i ∈ S, ordCompl[3] (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [prod_insert ha, Nat.ordCompl_mul, ih]

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual global unit-one event is exactly the product of all its prime-local tests.
-/
theorem gaussianUnitOneIffPrimeFactors {n : ℕ} (hn : 0 < n) :
    ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1 ↔
      ∀ p ∈ n.primeFactors, gaussianUnitExponentAllowed p (n.factorization p) := by
  rw [idealDivisorCount_prod_primeFactors GaussianNumberField hn.ne', ordComplThreeProd]
  rw [Finset.prod_eq_one_iff_of_one_le (fun p hp =>
    Nat.ordCompl_pos 3 (LambertDigits.NumberFields.Galois.galois_local_positive GaussianNumberField
      (Nat.prime_of_mem_primeFactors hp) _).ne')]
  exact forall₂_congr (fun p hp =>
    (gaussianUnitExponentAllowedIff (Nat.prime_of_mem_primeFactors hp) _).symm)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the original signed unit mark has precisely the same literal CRT tests.
-/
theorem gaussianOriginalUnitOneIffPrimeFactors {n : ℕ} (hn : 0 < n) :
    gaussianData.unitMark n = 1 ↔
      ∀ p ∈ n.primeFactors, gaussianUnitExponentAllowed p (n.factorization p) := by
  rw [gaussianDataUnitMark hn]
  norm_cast
  exact gaussianUnitOneIffPrimeFactors hn

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitOneTwoPow
#print axioms LambertDigits.Partial.gaussianUnitOneSplitPow
#print axioms LambertDigits.Partial.gaussianUnitOneInertPow
#print axioms LambertDigits.Partial.gaussianUnitExponentAllowedIff
#print axioms LambertDigits.Partial.gaussianUnitOneIffPrimeFactors
#print axioms LambertDigits.Partial.gaussianOriginalUnitOneIffPrimeFactors

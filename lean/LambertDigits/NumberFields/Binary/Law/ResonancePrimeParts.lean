import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic
import LambertDigits.Additive.Model.TamePrimeParts

/-!
# The actual small exponent E(A/d) and its codegree budget

All exceptional primes lie below the fixed small bound. For d≤D, the
large contribution is independent of d; the small component costs exactly
A0+C*Omega_{p≤D}. No monotonicity of E on divisors is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def smallExponent (D n : ℕ) : ℕ :=
  (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
    ∑ p ∈ (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D),
      d.e p (n.factorization p)

def largeExponent (D n : ℕ) : ℕ :=
  ∑ p ∈ LambertDigits.Arithmetic.Model.largePrimeFactors D n, d.e p (n.factorization p)

theorem exponent_split (D n : ℕ) (hS : ∀ p ∈ d.factors.S₀, p ≤ D) :
    d.exponent n = d.largeExponent D n + d.smallExponent D n := by
  have hlarge : ((n.primeFactors \ d.factors.S₀).filter (fun p => ¬p ≤ D)) =
      LambertDigits.Arithmetic.Model.largePrimeFactors D n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, LambertDigits.Arithmetic.Model.largePrimeFactors, not_le]
    constructor
    · rintro ⟨⟨hp, _⟩, hD⟩
      exact ⟨hp, hD⟩
    · rintro ⟨hp, hD⟩
      exact ⟨⟨hp, fun hpS => (not_le_of_gt hD) (hS p hpS)⟩, hD⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (n.primeFactors \ d.factors.S₀)
    (fun p => p ≤ D) (fun p => d.e p (n.factorization p))
  rw [hlarge] at hsplit
  unfold PartiallyActiveData.exponent largeExponent smallExponent
  rw [Nat.support_factorization]
  omega

/-- The large local valuations do not change after dividing by d≤D. -/
theorem largeExponent_div_eq {D A q : ℕ} (hA : A ≠ 0) (hq : 0 < q)
    (hqA : q ∣ A) (hqD : q ≤ D) : d.largeExponent D (A / q) = d.largeExponent D A := by
  unfold largeExponent
  rw [LambertDigits.Arithmetic.Model.large_prime_factors_div hA hq hqA hqD]
  apply Finset.sum_congr rfl
  intro p hp
  rw [LambertDigits.Additive.Model.factorization_div_eq_of_lt hqA
    (lt_of_le_of_lt hqD (Finset.mem_filter.mp hp).2)]

theorem exponent_div_split {D A q : ℕ} (hA : A ≠ 0) (hq : 0 < q)
    (hqA : q ∣ A) (hqD : q ≤ D) (hS : ∀ p ∈ d.factors.S₀, p ≤ D) :
    d.exponent (A / q) = d.largeExponent D A + d.smallExponent D (A / q) := by
  rw [d.exponent_split D (A / q) hS, d.largeExponent_div_eq hA hq hqA hqD]

private theorem small_valuation_sum (D n : ℕ) (hS : ∀ p ∈ d.factors.S₀, p ≤ D) :
    (∑ p ∈ d.factors.S₀, n.factorization p) +
      (∑ p ∈ (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D), n.factorization p) =
        LambertDigits.Arithmetic.Model.smallOmega D n := by
  have hsmall : (∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D n ∩ d.factors.S₀,
      n.factorization p) = ∑ p ∈ d.factors.S₀, n.factorization p := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro p hp hnot
    apply Finsupp.notMem_support_iff.mp
    intro hpf
    have hpn : p ∈ n.primeFactors := by simpa only [Nat.support_factorization] using hpf
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpn, hS p hp⟩, hp⟩)
  have hrest : (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D) =
      LambertDigits.Arithmetic.Model.smallPrimeFactors D n \ d.factors.S₀ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, LambertDigits.Arithmetic.Model.smallPrimeFactors]
    tauto
  rw [← hsmall, hrest]
  exact Finset.sum_inter_add_sum_sdiff _ _ _

theorem smallExponent_le (D n : ℕ) (hS : ∀ p ∈ d.factors.S₀, p ≤ D) :
    (d.smallExponent D n : ℝ) ≤ d.initialExponent + d.C * LambertDigits.Arithmetic.Model.smallOmega D n := by
  have h₁ : (∑ p ∈ d.factors.S₀, (d.e p (n.factorization p) : ℝ)) ≤
      ∑ p ∈ d.factors.S₀, ((d.e p 0 : ℝ) + d.C * n.factorization p) :=
    Finset.sum_le_sum (fun p hp => d.exponent_exceptional p hp _)
  have h₂ : (∑ p ∈ (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D),
      (d.e p (n.factorization p) : ℝ)) ≤
      ∑ p ∈ (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D),
        d.C * n.factorization p := by
    apply Finset.sum_le_sum
    intro p hp
    have hmem := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    exact d.exponent_ordinary p (Nat.prime_of_mem_primeFactors hmem.1) hmem.2 _
  have hv := d.small_valuation_sum D n hS
  have hvR : (∑ p ∈ d.factors.S₀, (n.factorization p : ℝ)) +
      (∑ p ∈ (n.primeFactors \ d.factors.S₀).filter (fun p => p ≤ D),
        (n.factorization p : ℝ)) = LambertDigits.Arithmetic.Model.smallOmega D n := by exact_mod_cast hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h₁ h₂
  unfold smallExponent initialExponent
  push_cast
  have hcv := congrArg (fun x : ℝ => d.C * x) hvR
  nlinarith only [h₁, h₂, hcv]

/-- Monotonicity of the small valuation count, with no monotonicity of E. -/
theorem smallOmega_div_le {D A q : ℕ} (hA : A ≠ 0) (hqA : q ∣ A) :
    LambertDigits.Arithmetic.Model.smallOmega D (A / q) ≤ LambertDigits.Arithmetic.Model.smallOmega D A := by
  unfold LambertDigits.Arithmetic.Model.smallOmega
  calc
    _ ≤ ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D (A / q), A.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Nat.factorization_div hqA, Finsupp.tsub_apply]
      exact Nat.sub_le _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (LambertDigits.Arithmetic.Model.small_prime_factors_div_subset hA hqA) (fun p hp hnot => Nat.zero_le _)

/-- The actual small component of E(A/q) is controlled by the original small
Omega deletion criterion of A, even if E decreases at prime powers. -/
theorem smallExponent_div_le {D A q : ℕ} (hA : A ≠ 0) (hqA : q ∣ A)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D) :
    (d.smallExponent D (A / q) : ℝ) ≤
      d.initialExponent + d.C * LambertDigits.Arithmetic.Model.smallOmega D A := by
  apply (d.smallExponent_le D (A / q) hS).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast smallOmega_div_le hA hqA
  · linarith [d.one_le_C]

/-- Divisor bound for the whole local exponent, including A0. -/
theorem exponent_div_le_nat {A a C : ℕ} (hA : A ≠ 0) (haA : a ∣ A)
    (hC : d.C ≤ (C : ℝ)) :
    d.exponent (A / a) ≤ d.initialExponent + C * ArithmeticFunction.cardFactors A := by
  have hh := d.exponent_le_initial_add_Omega (A / a)
  have hv : (ArithmeticFunction.cardFactors (A / a) : ℝ) ≤ ArithmeticFunction.cardFactors A := by
    exact_mod_cast LambertDigits.Additive.Model.cardFactors_div_le hA haA
  have hm := mul_le_mul hC hv (Nat.cast_nonneg _) (Nat.cast_nonneg C)
  exact_mod_cast hh.trans (add_le_add le_rfl hm)

#print axioms exponent_div_split
#print axioms smallExponent_div_le
#print axioms exponent_div_le_nat
end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law

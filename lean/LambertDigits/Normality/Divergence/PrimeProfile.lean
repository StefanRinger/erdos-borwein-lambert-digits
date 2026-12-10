import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def primeProfile (W : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod W, by simp⟩

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem primeProfile_apply_ne_zero (W : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    primeProfile W n = n.factorization.prod W := by
  simp [primeProfile, hn]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem primeProfile_one (W : ℕ → ℕ → ℝ) :
    primeProfile W 1 = 1 := by
  simp [primeProfile]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem primeProfile_isMultiplicative (W : ℕ → ℕ → ℝ) :
    (primeProfile W).IsMultiplicative := by
  refine ⟨primeProfile_one W, ?_⟩
  intro m n hcop
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [primeProfile_apply_ne_zero _ (Nat.mul_ne_zero hm hn),
    primeProfile_apply_ne_zero _ hm, primeProfile_apply_ne_zero _ hn,
    Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint]
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem primeProfile_nonneg (W : ℕ → ℕ → ℝ)
    (hW : ∀ p v, 0 ≤ W p v) (n : ℕ) :
    0 ≤ primeProfile W n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [primeProfile_apply_ne_zero _ hn]
  exact prod_nonneg (fun p _ => hW p _)

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem primeProfile_prime_pow (W : ℕ → ℕ → ℝ)
    (hW0 : ∀ p, W p 0 = 1) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    primeProfile W (p ^ v) = W p v := by
  rw [primeProfile_apply_ne_zero _ (pow_ne_zero _ hp.ne_zero),
    hp.factorization_pow]
  exact Finsupp.prod_single_index (by simp only [hW0])

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def reciprocalProfile (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem reciprocalProfile_apply
    (f : ArithmeticFunction ℝ) (n : ℕ) :
    reciprocalProfile f n = f n / (n : ℝ) := rfl

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem reciprocalProfile_isMultiplicative {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) :
    (reciprocalProfile f).IsMultiplicative := by
  refine ⟨by simp [reciprocalProfile, hf.map_one], ?_⟩
  intro m n hcop
  simp only [reciprocalProfile_apply, hf.map_mul_of_coprime hcop,
    Nat.cast_mul]
  exact (div_mul_div_comm (f m) (m : ℝ) (f n) (n : ℝ)).symm

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem divisorSum_eq_primePowerProduct {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, f d) =
      ∏ p ∈ n.primeFactors,
        ∑ v ∈ range (n.factorization p + 1), f (p ^ v) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [(hf.mul hz).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.coe_mul_zeta_apply,
    Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem factorial_primeFactors (N : ℕ) :
    (Nat.factorial N).primeFactors = N.primesLE := by
  ext p
  constructor
  · intro hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hdvd, _⟩
    exact Nat.mem_primesLE.mpr ⟨hpp.dvd_factorial.mp hdvd, hpp⟩
  · intro hp
    rcases Nat.mem_primesLE.mp hp with ⟨hle, hpp⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hpp, hpp.dvd_factorial.mpr hle, Nat.factorial_ne_zero N⟩

/-- Paper: lem:active-mean (Lemma F.4), finite convolution averaging. -/
theorem convolutionMean_le_factorialEuler {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hf0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * ArithmeticFunction.zeta) n) ≤
      (N : ℝ) *
        ∏ p ∈ N.primesLE,
          ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
            f (p ^ v) / (p : ℝ) ^ v := by
  have hsub : Ioc 0 N ⊆ (Nat.factorial N).divisors := by
    intro n hn
    rcases mem_Ioc.mp hn with ⟨hn0, hnN⟩
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial hn0 hnN, Nat.factorial_ne_zero N⟩
  have hs : (∑ n ∈ Ioc 0 N, f n / (n : ℝ)) ≤
      ∑ n ∈ (Nat.factorial N).divisors, f n / (n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => div_nonneg (hf0 n) (Nat.cast_nonneg n))
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, f n * ((N : ℝ) / (n : ℝ)) := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (hf0 n)
    _ = (N : ℝ) * ∑ n ∈ Ioc 0 N, f n / (n : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ ≤ (N : ℝ) *
        ∑ n ∈ (Nat.factorial N).divisors, f n / (n : ℝ) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
    _ = _ := by
      congr 1
      simpa only [reciprocalProfile_apply, Nat.cast_pow,
        factorial_primeFactors] using
        divisorSum_eq_primePowerProduct
          (reciprocalProfile_isMultiplicative hf) (Nat.factorial_ne_zero N)

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4):
    a finite nonnegative geometric sum is bounded by the full geometric value. -/
theorem finiteGeometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (k : ℕ) :
    (∑ v ∈ range k, r ^ v) ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [geom_sum_mul_of_le_one hr1.le]
  have hpow : 0 ≤ r ^ k := pow_nonneg hr0 k
  linarith

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero
#print axioms LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero
#check LambertDigits.Normality.Divergence.primeProfile_one
#print axioms LambertDigits.Normality.Divergence.primeProfile_one
#check LambertDigits.Normality.Divergence.primeProfile_isMultiplicative
#print axioms LambertDigits.Normality.Divergence.primeProfile_isMultiplicative
#check LambertDigits.Normality.Divergence.primeProfile_nonneg
#print axioms LambertDigits.Normality.Divergence.primeProfile_nonneg
#check LambertDigits.Normality.Divergence.primeProfile_prime_pow
#print axioms LambertDigits.Normality.Divergence.primeProfile_prime_pow
#check LambertDigits.Normality.Divergence.reciprocalProfile_apply
#print axioms LambertDigits.Normality.Divergence.reciprocalProfile_apply
#check LambertDigits.Normality.Divergence.reciprocalProfile_isMultiplicative
#print axioms LambertDigits.Normality.Divergence.reciprocalProfile_isMultiplicative
#check LambertDigits.Normality.Divergence.divisorSum_eq_primePowerProduct
#print axioms LambertDigits.Normality.Divergence.divisorSum_eq_primePowerProduct
#check LambertDigits.Normality.Divergence.factorial_primeFactors
#print axioms LambertDigits.Normality.Divergence.factorial_primeFactors
#check LambertDigits.Normality.Divergence.convolutionMean_le_factorialEuler
#print axioms LambertDigits.Normality.Divergence.convolutionMean_le_factorialEuler
#check LambertDigits.Normality.Divergence.finiteGeometric_le
#print axioms LambertDigits.Normality.Divergence.finiteGeometric_le

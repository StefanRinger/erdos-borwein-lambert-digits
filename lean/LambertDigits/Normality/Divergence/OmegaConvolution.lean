import LambertDigits.Normality.Divergence.PrimeProfile
import Mathlib.Data.Nat.Log

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def omegaConvolutionWeight (v : ℕ) : ℝ :=
  if v = 0 then 1 else (2 : ℝ) ^ (v - 1)

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem omegaConvolutionWeight_zero : omegaConvolutionWeight 0 = 1 := by
  simp [omegaConvolutionWeight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem omegaConvolutionWeight_succ (v : ℕ) :
    omegaConvolutionWeight (v + 1) = (2 : ℝ) ^ v := by
  simp [omegaConvolutionWeight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaConvolutionWeight_nonneg (v : ℕ) :
    0 ≤ omegaConvolutionWeight v := by
  unfold omegaConvolutionWeight
  split_ifs <;> positivity

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaConvolutionWeight_sum (v : ℕ) :
    (∑ i ∈ range (v + 1), omegaConvolutionWeight i) = (2 : ℝ) ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [show v + 1 + 1 = (v + 1) + 1 by rfl, sum_range_succ,
        ih, omegaConvolutionWeight_succ, pow_succ]
      ring

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaProfile_eq_convolution :
    primeProfile (fun _ v => (2 : ℝ) ^ v) =
      primeProfile (fun _ => omegaConvolutionWeight) * ArithmeticFunction.zeta := by
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (primeProfile (fun _ v => (2 : ℝ) ^ v)) (primeProfile_isMultiplicative _)
    (primeProfile (fun _ => omegaConvolutionWeight) * ArithmeticFunction.zeta)
    ((primeProfile_isMultiplicative _).mul hz)).mpr
  intro p v hp
  rw [primeProfile_prime_pow _ (fun _ => by simp) hp,
    ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [primeProfile_prime_pow _ (fun _ => omegaConvolutionWeight_zero) hp]
  exact (omegaConvolutionWeight_sum v).symm

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaProfile_apply {n : ℕ} (hn : 0 < n) :
    primeProfile (fun _ v => (2 : ℝ) ^ v) n =
      (2 : ℝ) ^ ArithmeticFunction.cardFactors n := by
  rw [primeProfile_apply_ne_zero _ (Nat.ne_of_gt hn),
    ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp only [Finsupp.prod, Finsupp.sum]
  exact prod_pow_eq_pow_sum _ _ _

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem twoPowOmega_eq_convolution {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ ArithmeticFunction.cardFactors n =
      (primeProfile (fun _ => omegaConvolutionWeight) * ArithmeticFunction.zeta) n := by
  rw [← omegaProfile_apply hn, omegaProfile_eq_convolution]

/-- Auxiliary construction for Paper: lem:active-mean (Lemma F.4). -/
def truncatedOmegaWeight (N p v : ℕ) : ℝ :=
  if p = 2 ∧ Nat.log 2 N < v then 0 else omegaConvolutionWeight v

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
@[simp] theorem truncatedOmegaWeight_zero (N p : ℕ) :
    truncatedOmegaWeight N p 0 = 1 := by
  simp [truncatedOmegaWeight]

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem truncatedOmegaWeight_nonneg (N p v : ℕ) :
    0 ≤ truncatedOmegaWeight N p v := by
  unfold truncatedOmegaWeight
  split_ifs
  · positivity
  · exact omegaConvolutionWeight_nonneg v

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem truncatedOmegaProfile_apply {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    primeProfile (truncatedOmegaWeight N) n =
      primeProfile (fun _ => omegaConvolutionWeight) n := by
  have hdiv : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mpr le_rfl
  have hcut : n.factorization 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.le_of_dvd hn hdiv).trans hnN)
  rw [primeProfile_apply_ne_zero _ (Nat.ne_of_gt hn),
    primeProfile_apply_ne_zero _ (Nat.ne_of_gt hn)]
  apply prod_congr rfl
  intro p _
  by_cases hp : p = 2
  · subst p
    simp [truncatedOmegaWeight, not_lt.mpr hcut]
  · simp [truncatedOmegaWeight, hp]

/-- Paper: lem:active-mean (Lemma F.4), the necessary finite cutoff at two. -/
theorem omegaPrefix_eq_truncatedConvolution (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ ArithmeticFunction.cardFactors n) =
      ∑ n ∈ Ioc 0 N,
        (primeProfile (truncatedOmegaWeight N) * ArithmeticFunction.zeta) n := by
  calc
    _ = ∑ n ∈ Ioc 0 N,
        (primeProfile (fun _ => omegaConvolutionWeight) * ArithmeticFunction.zeta) n := by
      apply sum_congr rfl
      intro n hn
      exact twoPowOmega_eq_convolution (mem_Ioc.mp hn).1
    _ = ∑ n ∈ Ioc 0 N,
        primeProfile (fun _ => omegaConvolutionWeight) n * (N / n : ℕ) :=
      ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ N
    _ = ∑ n ∈ Ioc 0 N,
        primeProfile (truncatedOmegaWeight N) n * (N / n : ℕ) := by
      apply sum_congr rfl
      intro n hn
      rw [truncatedOmegaProfile_apply (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2]
    _ = _ := (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ N).symm

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.omegaConvolutionWeight_zero
#print axioms LambertDigits.Normality.Divergence.omegaConvolutionWeight_zero
#check LambertDigits.Normality.Divergence.omegaConvolutionWeight_succ
#print axioms LambertDigits.Normality.Divergence.omegaConvolutionWeight_succ
#check LambertDigits.Normality.Divergence.omegaConvolutionWeight_nonneg
#print axioms LambertDigits.Normality.Divergence.omegaConvolutionWeight_nonneg
#check LambertDigits.Normality.Divergence.omegaConvolutionWeight_sum
#print axioms LambertDigits.Normality.Divergence.omegaConvolutionWeight_sum
#check LambertDigits.Normality.Divergence.omegaProfile_eq_convolution
#print axioms LambertDigits.Normality.Divergence.omegaProfile_eq_convolution
#check LambertDigits.Normality.Divergence.omegaProfile_apply
#print axioms LambertDigits.Normality.Divergence.omegaProfile_apply
#check LambertDigits.Normality.Divergence.twoPowOmega_eq_convolution
#print axioms LambertDigits.Normality.Divergence.twoPowOmega_eq_convolution
#check LambertDigits.Normality.Divergence.truncatedOmegaWeight_zero
#print axioms LambertDigits.Normality.Divergence.truncatedOmegaWeight_zero
#check LambertDigits.Normality.Divergence.truncatedOmegaWeight_nonneg
#print axioms LambertDigits.Normality.Divergence.truncatedOmegaWeight_nonneg
#check LambertDigits.Normality.Divergence.truncatedOmegaProfile_apply
#print axioms LambertDigits.Normality.Divergence.truncatedOmegaProfile_apply
#check LambertDigits.Normality.Divergence.omegaPrefix_eq_truncatedConvolution
#print axioms LambertDigits.Normality.Divergence.omegaPrefix_eq_truncatedConvolution

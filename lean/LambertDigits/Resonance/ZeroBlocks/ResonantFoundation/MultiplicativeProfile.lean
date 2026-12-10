import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Explicit nonnegative multiplicative profiles and a divisor-convolution majorant

The arithmetic function below is constructed from its literal prime-power
weights. Its multiplicativity is proved from factorization. If the weight at
exponent one is at most two, retaining only the repeated-prime weights gives
the pointwise majorant by the Dirichlet convolution with the divisor function.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

def profileAF (W : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun _ v => W v), by simp⟩

theorem profileAF_apply_ne_zero (W : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    profileAF W n = n.factorization.prod (fun _ v => W v) := by
  simp [profileAF, hn]

theorem profileAF_one (W : ℕ → ℝ) : profileAF W 1 = 1 := by
  simp [profileAF]

theorem profileAF_isMultiplicative (W : ℕ → ℝ) :
    (profileAF W).IsMultiplicative := by
  refine ⟨profileAF_one W, ?_⟩
  intro m n hcop
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [profileAF_apply_ne_zero _ (Nat.mul_ne_zero hm hn),
    profileAF_apply_ne_zero _ hm, profileAF_apply_ne_zero _ hn,
    Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint]
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors

theorem profileAF_nonneg (W : ℕ → ℝ) (hW : ∀ v, 0 ≤ W v) (n : ℕ) :
    0 ≤ profileAF W n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [profileAF_apply_ne_zero _ hn]
  exact prod_nonneg (fun _ _ => hW _)

theorem profileAF_prime_pow (W : ℕ → ℝ) (hW0 : W 0 = 1)
    {p : ℕ} (hp : p.Prime) (v : ℕ) : profileAF W (p ^ v) = W v := by
  rw [profileAF_apply_ne_zero _ (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (by simp only [hW0])

theorem profileAF_eq_profileProduct_rpow (G : ℕ → ℕ) (η : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    profileAF (fun v => (G v : ℝ) ^ η) n = (profileProduct G n : ℝ) ^ η := by
  rw [profileAF_apply_ne_zero _ hn]
  simp only [Finsupp.prod, Nat.support_factorization, profileProduct, Nat.cast_prod]
  induction n.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [prod_insert hp, prod_insert hp, ih, Real.mul_rpow (by positivity) (by positivity)]

def repeatedWeight (W : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v = 0 then 1 else if v = 1 then 0 else W v

theorem repeatedWeight_nonneg (W : ℕ → ℝ) (hW : ∀ v, 0 ≤ W v) (v : ℕ) :
    0 ≤ repeatedWeight W v := by
  unfold repeatedWeight
  split_ifs
  · norm_num
  · norm_num
  · exact hW _

def repeatedAF (W : ℕ → ℝ) : ArithmeticFunction ℝ := profileAF (repeatedWeight W)

theorem repeatedAF_nonneg (W : ℕ → ℝ) (hW : ∀ v, 0 ≤ W v) (n : ℕ) :
    0 ≤ repeatedAF W n := profileAF_nonneg _ (repeatedWeight_nonneg W hW) n

theorem repeatedAF_one (W : ℕ → ℝ) : repeatedAF W 1 = 1 := profileAF_one _

theorem repeatedAF_prime_pow (W : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    repeatedAF W (p ^ v) = repeatedWeight W v := by
  exact profileAF_prime_pow _ (by simp [repeatedWeight]) hp v

def divisorAF : ArithmeticFunction ℝ := ArithmeticFunction.sigma 0

theorem divisorAF_nonneg (n : ℕ) : 0 ≤ divisorAF n := by
  change 0 ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)
  positivity

theorem divisorAF_one : divisorAF 1 = 1 := by simp [divisorAF]

theorem divisorAF_prime {p : ℕ} (hp : p.Prime) : divisorAF p = 2 := by
  change ((ArithmeticFunction.sigma 0 p : ℕ) : ℝ) = 2
  norm_cast
  simpa only [pow_one] using (ArithmeticFunction.sigma_zero_apply_prime_pow hp (i := 1))

theorem divisorAF_isMultiplicative : divisorAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_sigma.natCast

theorem divisor_repeated_convolution_nonneg (W : ℕ → ℝ) (hW : ∀ v, 0 ≤ W v) (n : ℕ) :
    0 ≤ (divisorAF * repeatedAF W) n := by
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg (fun x hx => mul_nonneg (divisorAF_nonneg _) (repeatedAF_nonneg W hW _))

theorem profileAF_prime_pow_le_divisor_convolution (W : ℕ → ℝ)
    (hW0 : W 0 = 1) (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 2)
    {p : ℕ} (hp : p.Prime) (v : ℕ) :
    profileAF W (p ^ v) ≤ (divisorAF * repeatedAF W) (p ^ v) := by
  rw [profileAF_prime_pow W hW0 hp v]
  by_cases hv0 : v = 0
  · simp [hv0, hW0, divisorAF_one, repeatedAF_one]
  by_cases hv1 : v = 1
  · subst v
    simp only [pow_one]
    rw [ArithmeticFunction.mul_apply]
    have hs := single_le_sum (fun x hx =>
      mul_nonneg (divisorAF_nonneg x.1) (repeatedAF_nonneg W hW x.2))
      (show (p, 1) ∈ p.divisorsAntidiagonal by
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hp.ne_zero⟩)
    simp only [divisorAF_prime hp, repeatedAF_one, mul_one] at hs
    exact hW1.trans hs
  · rw [ArithmeticFunction.mul_apply]
    have hs := single_le_sum (fun x hx =>
      mul_nonneg (divisorAF_nonneg x.1) (repeatedAF_nonneg W hW x.2))
      (show (1, p ^ v) ∈ (p ^ v).divisorsAntidiagonal by
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, pow_ne_zero _ hp.ne_zero⟩)
    simpa only [divisorAF_one, one_mul, repeatedAF_prime_pow W hp,
      repeatedWeight, if_neg hv0, if_neg hv1] using hs

theorem profileAF_le_divisor_convolution (W : ℕ → ℝ)
    (hW0 : W 0 = 1) (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 2) (n : ℕ) :
    profileAF W n ≤ (divisorAF * repeatedAF W) n := by
  by_cases hn : n = 0
  · simp [hn]
  have hm : (divisorAF * repeatedAF W).IsMultiplicative :=
    divisorAF_isMultiplicative.mul (profileAF_isMultiplicative _)
  rw [(profileAF_isMultiplicative W).multiplicative_factorization _ hn,
    hm.multiplicative_factorization _ hn]
  apply prod_le_prod₀
  · intro p hp
    exact profileAF_nonneg W hW _
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    exact profileAF_prime_pow_le_divisor_convolution W hW0 hW hW1 hpp _

def reciprocalAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

theorem reciprocalAF_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    reciprocalAF f n = f n / (n : ℝ) := rfl

theorem reciprocalAF_isMultiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (reciprocalAF f).IsMultiplicative := by
  refine ⟨by simp [reciprocalAF, hf.map_one], ?_⟩
  intro m n hcop
  simp only [reciprocalAF_apply, hf.map_mul_of_coprime hcop, Nat.cast_mul]
  exact (div_mul_div_comm (f m) (m : ℝ) (f n) (n : ℝ)).symm

theorem reciprocalAF_nonneg {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    0 ≤ reciprocalAF f n := div_nonneg (hf n) (Nat.cast_nonneg _)

theorem sum_divisors_eq_prime_power_product {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, f d) =
      ∏ p ∈ n.primeFactors, ∑ v ∈ range (n.factorization p + 1), f (p ^ v) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [(hf.mul hz).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end
end LambertDigits.Digits.Foundation.Resonant

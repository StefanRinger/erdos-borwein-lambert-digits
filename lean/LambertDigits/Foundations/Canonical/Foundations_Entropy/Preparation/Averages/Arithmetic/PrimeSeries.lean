import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.DivisorTransform
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Examples
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Criterion

/-! # Prime-restricted divisor counts and their Lambert series

Theorem uses the actual arithmetic series of `ω_P`. This file defines that
integer-valued function, verifies the additive hypotheses, and proves the series
identity without assuming convergence of the reciprocal-prime sum.
-/

open Finset

namespace LambertDigits.Averages

/-- The number `ω_P(n)` of distinct prime divisors belonging to `P`.
-/
noncomputable def littleOmegaOn (P : Set ℕ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, primeWeights P p

/-- Prime indicator weights have absolute value at most one. -/
theorem abs_primeWeights_le_one (P : Set ℕ) (p : ℕ) : |(primeWeights P p : ℝ)| ≤ 1 := by
  by_cases hp : p ∈ P <;> simp [primeWeights, Set.indicator, hp]

open Classical in
/-- The prime-restricted arithmetic function is the literal count of its prime divisors. -/
theorem littleOmegaOn_eq_card (P : Set ℕ) (n : ℕ) :
    littleOmegaOn P n = ((n.primeFactors.filter fun p => p ∈ P).card : ℤ) := by
  classical
  simp [littleOmegaOn, primeWeights, Set.indicator, sum_boole]

/-- Coprime multiplication adds the prime-restricted divisor counts.
-/
theorem littleOmegaOn_isArithmeticAdditive (P : Set ℕ) :
    IsArithmeticAdditive (littleOmegaOn P) := by
  intro m n hm hn hmn
  simp only [littleOmegaOn, Nat.primeFactors_mul hm hn, sum_union hmn.disjoint_primeFactors]

/-- A positive prime power contributes exactly its prime's indicator. -/
theorem littleOmegaOn_prime_pow (P : Set ℕ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    littleOmegaOn P (p ^ k) = primeWeights P p := by
  simp [littleOmegaOn, Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp]

/-- The prime-power growth constant for `ω_P` is one.
-/
theorem littleOmegaOn_primePowerBound (P : Set ℕ) : PrimePowerBound (littleOmegaOn P) 1 := by
  intro p k hp hk
  rw [littleOmegaOn_prime_pow P hp hk, one_mul]
  exact (abs_primeWeights_le_one P p).trans (by exact_mod_cast hk)

/-- With all primes allowed, the function is Mathlib's `cardDistinctFactors`. -/
theorem littleOmegaOn_all_primes (n : ℕ) :
    littleOmegaOn {p : ℕ | p.Prime} n = littleOmega n := by
  have heq : littleOmegaOn {p : ℕ | p.Prime} n = (n.primeFactors.card : ℤ) := by
    calc littleOmegaOn {p : ℕ | p.Prime} n = ∑ _p ∈ n.primeFactors, (1 : ℤ) := by
          apply sum_congr rfl
          intro p hp
          exact Set.indicator_of_mem (Nat.prime_of_mem_primeFactors hp) _
      _ = (n.primeFactors.card : ℤ) := by simp
  rw [heq]
  simp only [littleOmega, ArithmeticFunction.cardDistinctFactors_apply]
  exact congrArg (fun n : ℕ => (n : ℤ)) (List.card_toFinset (l := n.primeFactorsList))

/-- The divisor transform of prime indicators is exactly `ω_P`.
-/
theorem lambertDivisorSum_primeWeights (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    lambertDivisorSum (primeWeights P) n = littleOmegaOn P n := by
  rw [lambertDivisorSum, littleOmegaOn, Nat.primeFactors_eq_to_filter_divisors_prime,
    sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ P
  · simp [primeWeights, Set.indicator_of_mem hp, hP p hp, (hP p hp).two_le]
  · simp [primeWeights, Set.indicator_of_notMem hp]

/-- Bounded integer Lambert coefficients give absolute convergence, independently
of any reciprocal-divisor summability.
-/
theorem summable_norm_lambertTerm_of_bound {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ q, |(c q : ℝ)| ≤ M) :
    Summable (fun q : ℕ => ‖lambertTerm B c q‖) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hs := (summable_geometric_of_lt_one
    (by positivity : (0 : ℝ) ≤ (B : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hb)).mul_left (2 * M)
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) hs
  by_cases hq : 2 ≤ q
  · have hpow := two_le_pow_of_two_le hB (by omega : 1 ≤ q)
    have hp0 : (0 : ℝ) < (B : ℝ) ^ q := by positivity
    have hden := pow_sub_one_pos hB (by omega : 1 ≤ q)
    rw [lambertTerm, if_pos hq, Real.norm_eq_abs, abs_div, abs_of_pos hden]
    calc |(c q : ℝ)| / ((B : ℝ) ^ q - 1)
        ≤ M / ((B : ℝ) ^ q - 1) := div_le_div_of_nonneg_right (hc q) hden.le
      _ ≤ 2 * M / (B : ℝ) ^ q := by
          apply (div_le_div_iff₀ hden hp0).mpr
          nlinarith [mul_nonneg hM (sub_nonneg.mpr hpow)]
      _ = (2 * M) * (B : ℝ)⁻¹ ^ q := by rw [inv_pow, div_eq_mul_inv]
  · simp only [lambertTerm, if_neg hq, norm_zero]
    positivity

/-- Prime Lambert series converge absolutely even for divergent reciprocal-prime sums. -/
theorem summable_norm_primeLambertTerms {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) :
    Summable (fun q : ℕ => ‖lambertTerm B (primeWeights P) q‖) :=
  summable_norm_lambertTerm_of_bound hB zero_le_one (abs_primeWeights_le_one P)

/-- The exact identity `α_{P,B}=Σ_{n≥1}ω_P(n)/B^n` from Theorem.
-/
theorem primeLambert_eq_littleOmegaOnSeries {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) : primeLambert B P = additiveSeries B (littleOmegaOn P) := by
  rw [primeLambert_eq_lambert B P hP,
    lambert_eq_additiveSeries_divisorSum hB (summable_norm_primeLambertTerms hB P)]
  congr 1
  funext n
  exact lambertDivisorSum_primeWeights P hP n

/-- The all-prime Lambert constant is exactly the series of Mathlib's distinct-factor count. -/
theorem primeLambert_all_eq_littleOmegaSeries {B : ℕ} (hB : 2 ≤ B) :
    primeLambert B {p : ℕ | p.Prime} = littleOmegaSeries B := by
  rw [primeLambert_eq_littleOmegaOnSeries hB {p : ℕ | p.Prime} (fun _ hp => hp)]
  unfold littleOmegaSeries
  congr 1
  funext n
  exact littleOmegaOn_all_primes n

/-- At a prime, `ω_P` is exactly the prime-set indicator. -/
theorem littleOmegaOn_prime (P : Set ℕ) {p : ℕ} (hp : p.Prime) :
    littleOmegaOn P p = primeWeights P p := by
  simp [littleOmegaOn, hp.primeFactors]

/-- The active-prime reciprocal series for `ω_P` is the original prime-set series. -/
theorem activePrimeReciprocals_littleOmegaOn (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) :
    activePrimeReciprocals (littleOmegaOn P) =
      P.indicator (fun p : ℕ => (1 : ℝ) / p) := by
  funext p
  by_cases hprime : p.Prime
  · rw [activePrimeReciprocals]
    simp only [Set.indicator, Set.mem_ofPred_eq, hprime, true_and,
      littleOmegaOn_prime P hprime]
    by_cases hp : p ∈ P <;> simp [primeWeights, Set.indicator, hp]
  · have hp : p ∉ P := fun hp => hprime (hP p hp)
    simp [activePrimeReciprocals, Set.indicator, hprime, hp]

/-- Divergence on `P` is exactly the active-prime hypothesis for `ω_P`.
-/
theorem littleOmegaOn_hasDivergentActivePrimes (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hdiv : ¬ Summable (P.indicator (fun p : ℕ => (1 : ℝ) / p))) :
    HasDivergentActivePrimes (littleOmegaOn P) := by
  rwa [HasDivergentActivePrimes, activePrimeReciprocals_littleOmegaOn P hP]

end LambertDigits.Averages

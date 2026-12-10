import LambertDigits.Pairs.FixedGap.DivisibilityProgressions
import LambertDigits.Pairs.FixedGap.PrimePowerBudget
import LambertDigits.Pairs.FixedGap.ModelParameters

/-! # The uniform prime-power cap cost in progressions -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the lcm density equals
the gcd density before any exceptional-prime estimate is made. -/
theorem modulusOverLcm {W d : ℕ} (hW : 0 < W) (hd : 0 < d) :
    (W : ℝ) / (Nat.lcm W d : ℝ) = (Nat.gcd W d : ℝ) / d := by
  have hl : (Nat.lcm W d : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hW hd).ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (div_eq_div_iff hl hd').mpr
  exact_mod_cast (Nat.gcd_mul_lcm W d).symm

/-- Paper: lem:sg-progressions (Lemma C.2), the gcd with a prime
power is bounded by the full p-primary factor of W. -/
theorem gcdPrimePowerLe {W p k : ℕ} (hW : 0 < W) (hp : p.Prime) :
    Nat.gcd W (p ^ k) ≤ p ^ W.factorization p := by
  obtain ⟨j, _hjk, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right W (p ^ k))
  have hjv : j ≤ W.factorization p := (hp.pow_dvd_iff_le_factorization hW.ne').mp (by
    rw [← he]
    exact Nat.gcd_dvd_left W (p ^ k))
  rw [he]
  exact pow_le_pow_right₀ hp.one_le hjv

/-- Paper: lem:sg-progressions (Lemma C.2), the cap divisibility
mass is p^{v_p(W)-k} plus the original rounding cost W/u. -/
theorem primePowerDivisibilityProgressionMass (u : ℝ) (hu : 0 < u)
    {W p : ℕ} (hW : 0 < W) (hp : p.Prime) (s h k : ℕ) :
    (W : ℝ) / u * ((divisibilityProgression u W s (p ^ k) h).card : ℝ) ≤
      (p : ℝ) ^ W.factorization p / (p : ℝ) ^ k + (W : ℝ) / u := by
  have hh := divisibilityProgressionMass u hu hW (pow_pos hp.pos k) s h
  rw [modulusOverLcm hW (pow_pos hp.pos k), Nat.cast_pow] at hh
  apply hh.trans
  apply add_le_add _ (le_refl _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast gcdPrimePowerLe hW hp)
    (pow_nonneg (Nat.cast_nonneg p) k)

/-- Paper: lem:sg-progressions (Lemma C.2), the ceil cap gives
the actual lower bound p^{k_p} ≥ λ³⁰. -/
theorem capPowerLower {u : ℝ} (hlam : 0 < LambertDigits.Correlation.Interface.lam u)
    {p : ℕ} (hp : p.Prime) :
    LambertDigits.Correlation.Interface.lam u ^ 30 ≤ (p : ℝ) ^ valuationCap u p := by
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hceil : 30 * Real.log (LambertDigits.Correlation.Interface.lam u) ≤
      (valuationCap u p : ℝ) * Real.log p :=
    (div_le_iff₀ hlogp).mp (Nat.le_ceil _)
  have he := Real.exp_le_exp.mpr hceil
  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hlam,
    Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp.pos)] at he
  exact he

/-- Paper: lem:sg-progressions (Lemma C.2), all primary factors
over a prime set cost at most its cardinality plus W. -/
theorem primePowerNumeratorBudget {W : ℕ} (hW : 0 < W) (S : Finset ℕ) :
    (∑ p ∈ S, (p : ℝ) ^ W.factorization p) ≤ (S.card : ℝ) + W := by
  have hpart : (∑ p ∈ S, if p ∈ W.primeFactors then (p : ℝ) ^ W.factorization p else 0) ≤
      (W : ℝ) := by
    rw [← sum_filter]
    apply (sum_le_sum_of_subset_of_nonneg (show S.filter (fun p => p ∈ W.primeFactors) ⊆
      W.primeFactors from fun p hp => (mem_filter.mp hp).2)
      (by intro p _ _; positivity)).trans (modulusPrimePowerBudgetReal hW)
  calc
    _ ≤ ∑ p ∈ S, (1 + if p ∈ W.primeFactors then (p : ℝ) ^ W.factorization p else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hmem : p ∈ W.primeFactors
      · simp only [if_pos hmem]
        linarith
      · have hv : W.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hmem)
        simp [hmem, hv]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add (le_refl _) hpart

/-- Paper: lem:sg-progressions (Lemma C.2), a uniform sum of the
actual cap exceptions at one site, with no P times W loss. -/
theorem capExceptionSumBound {u : ℝ} (hu : 0 < u) (hlam : 0 < LambertDigits.Correlation.Interface.lam u)
    {W : ℕ} (hW : 0 < W) (s h : ℕ) :
    (∑ p ∈ smallPrimes u, (W : ℝ) / u *
      ((divisibilityProgression u W s (p ^ valuationCap u p) h).card : ℝ)) ≤
        ((smallPrimes u).card + (W : ℝ)) / LambertDigits.Correlation.Interface.lam u ^ 30 +
          ((smallPrimes u).card : ℝ) * ((W : ℝ) / u) := by
  have hpow : 0 < LambertDigits.Correlation.Interface.lam u ^ 30 := pow_pos hlam 30
  calc
    _ ≤ ∑ p ∈ smallPrimes u,
        ((p : ℝ) ^ W.factorization p / LambertDigits.Correlation.Interface.lam u ^ 30 + (W : ℝ) / u) := by
      apply sum_le_sum
      intro p hp
      have hprime : p.Prime := (mem_filter.mp hp).2
      apply (primePowerDivisibilityProgressionMass u hu hW hprime s h _).trans
      apply add_le_add _ (le_refl _)
      exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg p) _) hpow
        (capPowerLower hlam hprime)
    _ = (∑ p ∈ smallPrimes u, (p : ℝ) ^ W.factorization p) / LambertDigits.Correlation.Interface.lam u ^ 30 +
        ((smallPrimes u).card : ℝ) * ((W : ℝ) / u) := by
      rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_right (primePowerNumeratorBudget hW _) hpow.le) (le_refl _)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.capExceptionSumBound

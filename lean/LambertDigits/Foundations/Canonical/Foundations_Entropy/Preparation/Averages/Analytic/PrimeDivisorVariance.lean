import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Variance
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Prime-divisor variance on an arbitrary progression

This is the finite second-moment estimate in Part 1 of Proposition. The
rounding error is explicit and uniform in the progression shift. Restricting the
prime set to at most the square root of the sample size gives an absolute error
of five. No estimate for the prime-counting function is used.
-/

open Finset

namespace LambertDigits.Averages

/-- Weighted contribution of distinct prime divisors from a finite set
(Proposition, Part 1).
-/
noncomputable def primeDivisorSum (P : Finset ℕ) (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  ∑ p ∈ P, c p * (if (p : ℤ) ∣ n then 1 else 0)

/-- Indicators of coprime divisibility events multiply to the product-modulus
indicator, with no upper bound on that modulus.
-/
theorem dvd_indicator_mul {p q : ℕ} (hcop : Nat.Coprime p q) (n : ℤ) :
    (if (p : ℤ) ∣ n then (1 : ℝ) else 0) *
        (if (q : ℤ) ∣ n then (1 : ℝ) else 0) =
      if ((p * q : ℕ) : ℤ) ∣ n then 1 else 0 := by
  have hiff : ((p * q : ℕ) : ℤ) ∣ n ↔ (p : ℤ) ∣ n ∧ (q : ℤ) ∣ n := by
    rw [Nat.cast_mul]
    constructor
    · intro h
      exact ⟨(dvd_mul_right (p : ℤ) q).trans h, (dvd_mul_left (q : ℤ) p).trans h⟩
    · intro h
      exact hcop.isCoprime.mul_dvd h.1 h.2
  simp only [hiff]
  by_cases hp : (p : ℤ) ∣ n <;> by_cases hq : (q : ℤ) ∣ n <;> simp [hp, hq]

/-- Two distinct prime indicators have the independent-model second moment up
to `1/J`, uniformly in the shift (Proposition, Part 1).
-/
theorem intervalSample_mean_prime_dvd_mul (a b : ℤ) (hab : a < b) (L p q : ℕ)
    (s : ℤ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hLp : Nat.Coprime L p) (hLq : Nat.Coprime L q) :
    |(intervalSample a b hab).mean (fun k =>
        (if (p : ℤ) ∣ (L : ℤ) * k + s then (1 : ℝ) else 0) *
        (if (q : ℤ) ∣ (L : ℤ) * k + s then (1 : ℝ) else 0)) -
      (1 / (p : ℝ)) * (1 / (q : ℝ))| ≤ 1 / ((b : ℝ) - a) := by
  simp_rw [dvd_indicator_mul ((Nat.coprime_primes hp hq).mpr hpq)]
  have h := intervalSample_mean_dvd a b hab L (p * q) s
    (Nat.mul_pos hp.pos hq.pos) (hLp.mul_right hLq)
  simpa only [Nat.cast_mul, one_div_mul_one_div] using h

/-- Explicit finite prime-divisor variance bound on a progression. The factor
`(K + 4K²)/J` comes only from absolute residue-count errors.
-/
theorem variance_primeDivisorSum_le (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (P : Finset ℕ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime L p)
    (hc : ∀ p ∈ P, |c p| ≤ M) :
    (intervalSample a b hab).variance (fun k => primeDivisorSum P c ((L : ℤ) * k + s)) ≤
      M ^ 2 * ((∑ p ∈ P, (1 : ℝ) / p) +
        ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) / ((b : ℝ) - a)) := by
  have hJ : (1 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast (by omega : 1 ≤ b - a)
  have hη : 0 ≤ 1 / ((b : ℝ) - a) := by positivity
  have hη1 : 1 / ((b : ℝ) - a) ≤ 1 := (div_le_one (by linarith)).mpr hJ
  have hμ : ∀ p ∈ P, |(1 : ℝ) / p| ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
    exact hp1
  have hX : ∀ p ∈ P, ∀ k ∈ (intervalSample a b hab).s,
      (if (p : ℤ) ∣ (L : ℤ) * k + s then (1 : ℝ) else 0) = 0 ∨
      (if (p : ℤ) ∣ (L : ℤ) * k + s then (1 : ℝ) else 0) = 1 := by
    intro p _ k _
    split_ifs <;> simp
  have h := (intervalSample a b hab).variance_weighted_zero_one_sum_le P c
    (fun p k => if (p : ℤ) ∣ (L : ℤ) * k + s then 1 else 0)
    (fun p => 1 / (p : ℝ)) hM hη hη1 hc hμ hX
    (fun p hp => intervalSample_mean_dvd a b hab L p s (hP p hp).pos (hcop p hp))
    (fun p hp q hq hpq => intervalSample_mean_prime_dvd_mul a b hab L p q s
      (hP p hp) (hP q hq) hpq (hcop p hp) (hcop q hq))
  simpa only [primeDivisorSum, mul_one_div] using h

/-- Below the square root of the sample size, the progression-rounding error is
at most five. This absolute constant is independent of `L` and of the shift `s`
(Proposition, Part 1).
-/
theorem variance_primeDivisorSum_le_add_five (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (P : Finset ℕ) (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime L p)
    (hc : ∀ p ∈ P, |c p| ≤ M) (hcard : (P.card : ℝ) ^ 2 ≤ (b : ℝ) - a) :
    (intervalSample a b hab).variance (fun k => primeDivisorSum P c ((L : ℤ) * k + s)) ≤
      M ^ 2 * ((∑ p ∈ P, (1 : ℝ) / p) + 5) := by
  have hJ : (0 : ℝ) < (b : ℝ) - a := by exact_mod_cast sub_pos.mpr hab
  have hK : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) P.card
  have herr : ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) / ((b : ℝ) - a) ≤ 5 := by
    rw [div_le_iff₀ hJ]
    linarith
  exact (variance_primeDivisorSum_le a b hab L s P c hM hP hcop hc).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (sq_nonneg M))

end LambertDigits.Averages

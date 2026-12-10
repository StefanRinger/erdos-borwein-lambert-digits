import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.TailMoments
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts
import Mathlib.Data.Nat.Factorization.Basic

/-! # Prime valuations on finite affine samples

Part 3 of Proposition reduces each active prime divisor of the progression
modulus to a prime valuation of an affine function with invertible slope. Its
tail events are single residue classes, for every prime-power modulus. This
file uses one common valuation cutoff and the finite bounds of `TailMoments`.
-/

open Finset

namespace LambertDigits.Averages

/-- Prime valuation of a nonzero integer, expressed through Mathlib's natural
factorization. At zero it follows Mathlib's convention and is zero
(Proposition, Parts 2 and 3).
-/
noncomputable def primeValuation (p : ℕ) (n : ℤ) : ℕ := n.natAbs.factorization p

/-- A valuation tail is exactly a prime-power divisibility event for nonzero
integers (Proposition, Parts 2 and 3).
-/
theorem tailIndicator_primeValuation {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0)
    (a : ℕ) : tailIndicator a (primeValuation p n) =
      if ((p ^ (a + 1) : ℕ) : ℤ) ∣ n then 1 else 0 := by
  have hiff : a < n.natAbs.factorization p ↔ ((p ^ (a + 1) : ℕ) : ℤ) ∣ n := by
    rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)]
    omega
  simp only [tailIndicator, primeValuation, hiff]

/-- A common bound on the integer size gives a common valuation cutoff, without
any restriction on the prime-power moduli used in the CRT.
-/
theorem primeValuation_le_of_natAbs_le_two_pow {p : ℕ} (hp : p.Prime) (n : ℤ) (A : ℕ)
    (hn : n.natAbs ≤ 2 ^ A) : primeValuation p n ≤ A := by
  exact Nat.factorization_le_of_le_pow (hn.trans (Nat.pow_le_pow_left hp.two_le A))

/-- Every valuation tail of an affine function with invertible slope has the
geometric-model mean up to `1/J`. The bound holds for all tail thresholds,
including prime-power moduli larger than the sample interval.
-/
theorem intervalSample_mean_valuation_tail (lo hi : ℤ) (hlt : lo < hi)
    (L p : ℕ) (s : ℤ) (hp : p.Prime) (hcop : Nat.Coprime L p)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0) (a : ℕ) :
    |(intervalSample lo hi hlt).mean
        (fun k => tailIndicator a (primeValuation p ((L : ℤ) * k + s))) -
      ((1 : ℝ) / p) ^ (a + 1)| ≤ 1 / ((hi : ℝ) - lo) := by
  have heq : (intervalSample lo hi hlt).mean
      (fun k => tailIndicator a (primeValuation p ((L : ℤ) * k + s))) =
      (intervalSample lo hi hlt).mean
        (fun k => if ((p ^ (a + 1) : ℕ) : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) :=
    (intervalSample lo hi hlt).mean_congr fun k hk =>
      tailIndicator_primeValuation hp (hn k hk) a
  rw [heq]
  simpa only [Nat.cast_pow, one_div_pow] using
    intervalSample_mean_dvd lo hi hlt L (p ^ (a + 1)) s
      (pow_pos hp.pos _) (hcop.pow_right _)

/-- Distinct-prime valuation tails of possibly different affine functions have
independent geometric-model means up to `1/J` (Proposition, Part 3).
-/
theorem intervalSample_mean_valuation_tail_mul (lo hi : ℤ) (hlt : lo < hi)
    (L L' p p' : ℕ) (s s' : ℤ) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hcop : Nat.Coprime L p) (hcop' : Nat.Coprime L' p')
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0)
    (hn' : ∀ k ∈ Ico lo hi, (L' : ℤ) * k + s' ≠ 0) (a b : ℕ) :
    |(intervalSample lo hi hlt).mean (fun k =>
        tailIndicator a (primeValuation p ((L : ℤ) * k + s)) *
        tailIndicator b (primeValuation p' ((L' : ℤ) * k + s'))) -
      ((1 : ℝ) / p) ^ (a + 1) * ((1 : ℝ) / p') ^ (b + 1)| ≤
        1 / ((hi : ℝ) - lo) := by
  have heq : (intervalSample lo hi hlt).mean (fun k =>
      tailIndicator a (primeValuation p ((L : ℤ) * k + s)) *
      tailIndicator b (primeValuation p' ((L' : ℤ) * k + s'))) =
      (intervalSample lo hi hlt).mean (fun k =>
        (if ((p ^ (a + 1) : ℕ) : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) *
        (if ((p' ^ (b + 1) : ℕ) : ℤ) ∣ (L' : ℤ) * k + s' then 1 else 0)) := by
    apply (intervalSample lo hi hlt).mean_congr
    intro k hk
    rw [tailIndicator_primeValuation hp (hn k hk),
      tailIndicator_primeValuation hp' (hn' k hk)]
  rw [heq]
  simpa only [Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div, one_div_pow] using
    intervalSample_mean_dvd_mul lo hi hlt L L' (p ^ (a + 1)) (p' ^ (b + 1)) s s'
      (pow_pos hp.pos _) (pow_pos hp'.pos _)
      (((Nat.coprime_primes hp hp').mpr hpp').pow (a + 1) (b + 1))
      (hcop.pow_right _) (hcop'.pow_right _)

/-- Uniform finite variance bound for prime valuations of independently chosen
invertible affine functions. The cutoff error is explicit; in Proposition,
Part 3, a logarithmic cutoff makes it vanish uniformly in the shifts.
-/
theorem variance_affine_primeValuation_sum_le (lo hi : ℤ) (hlt : lo < hi)
    (P : Finset ℕ) (L : ℕ → ℕ) (s : ℕ → ℤ) (c : ℕ → ℝ) (A : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hP : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, Nat.Coprime (L p) p) (hc : ∀ p ∈ P, |c p| ≤ M)
    (hn : ∀ p ∈ P, ∀ k ∈ Ico lo hi, (L p : ℤ) * k + s p ≠ 0)
    (hsize : ∀ p ∈ P, ∀ k ∈ Ico lo hi, ((L p : ℤ) * k + s p).natAbs ≤ 2 ^ A) :
    (intervalSample lo hi hlt).variance
        (fun k => ∑ p ∈ P, c p * (primeValuation p ((L p : ℤ) * k + s p) : ℝ)) ≤
      M ^ 2 * (64 * (∑ p ∈ P, (1 : ℝ) / p) +
        ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) * (A : ℝ) ^ 2 / ((hi : ℝ) - lo)) := by
  have hJ : (1 : ℝ) ≤ (hi : ℝ) - lo := by exact_mod_cast (by omega : 1 ≤ hi - lo)
  have hη : 0 ≤ 1 / ((hi : ℝ) - lo) := by positivity
  have hη1 : 1 / ((hi : ℝ) - lo) ≤ 1 := (div_le_one (by linarith)).mpr hJ
  have hq : ∀ p ∈ P, (1 : ℝ) / p ≤ 1 / 2 := by
    intro p hp
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hP p hp).two_le)
  simpa only [mul_one_div] using
    (intervalSample lo hi hlt).variance_weighted_nat_sum_le_of_tail_errors P c
      (fun p k => primeValuation p ((L p : ℤ) * k + s p)) (fun p => 1 / (p : ℝ)) A
      hM hη hη1 hc
      (fun p hp k hk => primeValuation_le_of_natAbs_le_two_pow (hP p hp) _ _
        (hsize p hp k hk))
      (fun p _ => by positivity) hq
      (fun p hp a _ => intervalSample_mean_valuation_tail lo hi hlt (L p) p (s p)
        (hP p hp) (hcop p hp) (hn p hp) a)
      (fun p hp p' hp' hpp' a _ b _ =>
        intervalSample_mean_valuation_tail_mul lo hi hlt (L p) (L p') p p' (s p) (s p')
          (hP p hp) (hP p' hp') hpp' (hcop p hp) (hcop p' hp') (hn p hp) (hn p' hp') a b)

end LambertDigits.Averages

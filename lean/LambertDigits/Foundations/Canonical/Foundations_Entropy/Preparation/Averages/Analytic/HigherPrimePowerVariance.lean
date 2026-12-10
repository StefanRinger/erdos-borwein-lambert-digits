import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeDivisorVariance
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.RankinDivisibility
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.TailMajorants
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ValuationVariance
import Mathlib.Analysis.PSeries

/-! # Uniform higher-prime-power variance

This proves the analytic estimate in Part 2 of Proposition by a direct
second moment. The divisibility majorant has exponent `3/4`; after removing the
first prime factor, its tails start at exponent two. Thus only the convergent
series `∑ n^(-3/2)` is needed, with no multiplicative-function Euler product.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The valuation after removing its first prime factor (Proposition, Part 2).
-/
noncomputable def higherPrimeValuation (p : ℕ) (n : ℤ) : ℕ := primeValuation p n - 1

/-- A higher-valuation tail begins with the square of its prime
(Proposition, Part 2).
-/
theorem tailIndicator_higherPrimeValuation {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0)
    (a : ℕ) : tailIndicator a (higherPrimeValuation p n) =
      if ((p ^ (a + 2) : ℕ) : ℤ) ∣ n then 1 else 0 := by
  have hiff : a < n.natAbs.factorization p - 1 ↔ ((p ^ (a + 2) : ℕ) : ℤ) ∣ n := by
    rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)]
    omega
  simp only [tailIndicator, higherPrimeValuation, primeValuation, hiff]

/-- Geometric ratio of the summable divisibility majorant
(Proposition, Part 2).
-/
noncomputable def higherTailRatio (p : ℕ) : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))

/-- The squared geometric ratio is the summable power `p^(-3/2)`
(Proposition, Part 2).
-/
theorem higherTailRatio_sq (p : ℕ) : higherTailRatio p ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [higherTailRatio, ← rpow_mul_natCast (Nat.cast_nonneg p)]
  norm_num

/-- Every prime has geometric ratio at most `3/4` (Proposition, Part 2).
-/
theorem higherTailRatio_le {p : ℕ} (hp : p.Prime) : higherTailRatio p ≤ 3 / 4 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : higherTailRatio p ^ 2 ≤ (1 : ℝ) / 2 := by
    rw [higherTailRatio_sq]
    calc (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = (1 : ℝ) / p := by rw [rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  nlinarith

/-- Natural powers commute with the real geometric-ratio exponent
(Proposition, Part 2).
-/
theorem natPow_rpow_neg_three_quarters (p k : ℕ) :
    ((p ^ k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = higherTailRatio p ^ k := by
  rw [Nat.cast_pow, higherTailRatio, ← rpow_natCast_mul (Nat.cast_nonneg p),
    mul_comm (k : ℝ), rpow_mul_natCast (Nat.cast_nonneg p)]

/-- The unrestricted Rankin majorant controls every higher-valuation tail
(Proposition, Part 2).
-/
theorem intervalSample_mean_higherValuation_tail_le (lo hi : ℤ) (hlt : lo < hi)
    (L p : ℕ) (s : ℤ) (hp : p.Prime) (hcop : Nat.Coprime L p) {H : ℝ} (hH : 1 ≤ H)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0)
    (hsize : ∀ k ∈ Ico lo hi, (((L : ℤ) * k + s).natAbs : ℝ) ≤ H) (a : ℕ) :
    (intervalSample lo hi hlt).mean
        (fun k => tailIndicator a (higherPrimeValuation p ((L : ℤ) * k + s))) ≤
      (1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)) * higherTailRatio p ^ (a + 2) := by
  have heq := (intervalSample lo hi hlt).mean_congr
    (fun k hk => tailIndicator_higherPrimeValuation hp (hn k hk) a)
  rw [heq]
  simpa only [natPow_rpow_neg_three_quarters] using
    intervalSample_mean_dvd_le_rpow lo hi hlt L (p ^ (a + 2)) s (pow_pos hp.pos _)
      (hcop.pow_right _) hH (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      hn hsize

/-- Distinct-prime higher-valuation tails have a product geometric majorant
(Proposition, Part 2).
-/
theorem intervalSample_mean_higherValuation_tail_mul_le (lo hi : ℤ) (hlt : lo < hi)
    (L p p' : ℕ) (s : ℤ) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hcop : Nat.Coprime L p) (hcop' : Nat.Coprime L p') {H : ℝ} (hH : 1 ≤ H)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0)
    (hsize : ∀ k ∈ Ico lo hi, (((L : ℤ) * k + s).natAbs : ℝ) ≤ H) (a b : ℕ) :
    (intervalSample lo hi hlt).mean (fun k =>
        tailIndicator a (higherPrimeValuation p ((L : ℤ) * k + s)) *
        tailIndicator b (higherPrimeValuation p' ((L : ℤ) * k + s))) ≤
      (1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)) *
        higherTailRatio p ^ (a + 2) * higherTailRatio p' ^ (b + 2) := by
  have hpp : Nat.Coprime (p ^ (a + 2)) (p' ^ (b + 2)) :=
    ((Nat.coprime_primes hp hp').mpr hpp').pow _ _
  have heq : (intervalSample lo hi hlt).mean (fun k =>
      tailIndicator a (higherPrimeValuation p ((L : ℤ) * k + s)) *
      tailIndicator b (higherPrimeValuation p' ((L : ℤ) * k + s))) =
      (intervalSample lo hi hlt).mean (fun k =>
        if ((p ^ (a + 2) * p' ^ (b + 2) : ℕ) : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) := by
    apply (intervalSample lo hi hlt).mean_congr
    intro k hk
    rw [tailIndicator_higherPrimeValuation hp (hn k hk),
      tailIndicator_higherPrimeValuation hp' (hn k hk), dvd_indicator_mul hpp]
  rw [heq]
  have h := intervalSample_mean_dvd_le_rpow lo hi hlt L
    (p ^ (a + 2) * p' ^ (b + 2)) s
    (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp'.pos _))
    ((hcop.pow_right _).mul_right (hcop'.pow_right _)) hH
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) hn hsize
  simpa only [Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    natPow_rpow_neg_three_quarters, mul_assoc] using h

/-- A single absolute constant bounds the squared ratios over any finite prime
set; the proof uses the ordinary convergent `3/2`-series (Proposition, Part 2).
-/
theorem exists_higherTailRatio_sq_sum_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : Finset ℕ, (∑ p ∈ P, higherTailRatio p ^ 2) ≤ K := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)), tsum_nonneg (fun n => by positivity), ?_⟩
  intro P
  simp only [higherTailRatio_sq]
  exact hs.sum_le_tsum P (fun n _ => by positivity)

/-- Direct second-moment bound for the higher-prime-power contribution. Its
constant does not depend on the cutoff, the prime set or the progression
(Proposition, Part 2).
-/
theorem mean_sq_higherPrimeValuation_sum_le (lo hi : ℤ) (hlt : lo < hi)
    (L : ℕ) (s : ℤ) (P : Finset ℕ) {H K : ℝ} (hH : 1 ≤ H)
    (hK : (∑ p ∈ P, higherTailRatio p ^ 2) ≤ K)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime L p)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0)
    (hsize : ∀ k ∈ Ico lo hi, (((L : ℤ) * k + s).natAbs : ℝ) ≤ H) :
    (intervalSample lo hi hlt).mean
        (fun k => (∑ p ∈ P, (higherPrimeValuation p ((L : ℤ) * k + s) : ℝ)) ^ 2) ≤
      64 * (1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)) * (K + K ^ 2) := by
  let S := intervalSample lo hi hlt
  let Z := fun p k => higherPrimeValuation p ((L : ℤ) * k + s)
  let C := 1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)
  have hJ : (0 : ℝ) < (hi : ℝ) - lo := by exact_mod_cast sub_pos.mpr hlt
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hZ : ∀ p ∈ P, ∀ k ∈ S.s, Z p k ≤ ⌈H⌉₊ := by
    intro p hp k hk
    have hsize' : ((L : ℤ) * k + s).natAbs ≤ ⌈H⌉₊ := by
      exact_mod_cast (hsize k hk).trans (Nat.le_ceil H)
    exact (Nat.sub_le _ _).trans (primeValuation_le_of_natAbs_le_two_pow (hP p hp) _ _
      (hsize'.trans (Nat.le_of_lt Nat.lt_two_pow_self)))
  have hq0 (p : ℕ) : 0 ≤ higherTailRatio p := rpow_nonneg (Nat.cast_nonneg p) _
  have hdiag : ∀ p ∈ P, S.mean (fun k => (Z p k : ℝ) ^ 2) ≤
      (64 * C) * higherTailRatio p ^ 2 := by
    intro p hp
    exact S.mean_sq_natCast_le_of_tail_bounds (Z p) ⌈H⌉₊ 2 (hZ p hp) hC
      (hq0 p) (higherTailRatio_le (hP p hp))
      (fun a _ => intervalSample_mean_higherValuation_tail_le lo hi hlt L p s
        (hP p hp) (hcop p hp) hH hn hsize a)
  have hpair : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      S.mean (fun k => (Z p k : ℝ) * (Z p' k : ℝ)) ≤
        (64 * C) * higherTailRatio p ^ 2 * higherTailRatio p' ^ 2 := by
    intro p hp p' hp' hpp'
    exact S.mean_natCast_mul_le_of_tail_bounds (Z p) (Z p') ⌈H⌉₊ 2 (hZ p hp) (hZ p' hp')
      hC (hq0 p) (by linarith [higherTailRatio_le (hP p hp)])
      (hq0 p') (by linarith [higherTailRatio_le (hP p' hp')])
      (fun a _ b _ => intervalSample_mean_higherValuation_tail_mul_le lo hi hlt L p p' s
        (hP p hp) (hP p' hp') hpp' (hcop p hp) (hcop p' hp') hH hn hsize a b)
  have h := S.mean_sq_sum_natCast_le_of_moment_bounds P Z higherTailRatio
    (by positivity : 0 ≤ 64 * C) hdiag hpair
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 64 * C))
  exact add_le_add hK (pow_le_pow_left₀ (sum_nonneg fun p _ => sq_nonneg _) hK 2)

/-- Absolute uniform variance constant for higher prime powers on every
progression. The constant is quantified before all progression and sample
parameters, as required by Proposition, Part 2.
-/
theorem exists_higherPrimePower_variance_constant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lo hi : ℤ) (hlt : lo < hi) (L : ℕ) (s : ℤ)
      (P : Finset ℕ) (c : ℕ → ℝ) (M H : ℝ),
      0 ≤ M → 1 ≤ H → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Nat.Coprime L p) →
      (∀ p ∈ P, |c p| ≤ M) → (∀ k ∈ Ico lo hi, (L : ℤ) * k + s ≠ 0) →
      (∀ k ∈ Ico lo hi, (((L : ℤ) * k + s).natAbs : ℝ) ≤ H) →
      (intervalSample lo hi hlt).variance
          (fun k => ∑ p ∈ P, c p * (higherPrimeValuation p ((L : ℤ) * k + s) : ℝ)) ≤
        C * M ^ 2 * (1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)) := by
  obtain ⟨K, hK0, hK⟩ := exists_higherTailRatio_sq_sum_bound
  refine ⟨1 + 64 * (K + K ^ 2), ?_, ?_⟩
  · have hpos : 0 ≤ 64 * (K + K ^ 2) := by positivity
    linarith
  intro lo hi hlt L s P c M H hM hH hP hcop hc hn hsize
  have hJ : (0 : ℝ) < (hi : ℝ) - lo := by exact_mod_cast sub_pos.mpr hlt
  have h := mean_sq_higherPrimeValuation_sum_le lo hi hlt L s P hH (hK P)
    hP hcop hn hsize
  have hv := (intervalSample lo hi hlt).variance_weighted_nat_sum_le_mean_sq P c
    (fun p k => higherPrimeValuation p ((L : ℤ) * k + s)) hM hc
  refine hv.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg M)).trans ?_)
  have hpos : 0 ≤ M ^ 2 * (1 + H ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo)) := by positivity
  nlinarith

end LambertDigits.Averages

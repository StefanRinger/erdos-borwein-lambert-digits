import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeBandVariance
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.RemainderDecomposition

/-! # Uniform variance of the arithmetic remainder

This file combines the three finite estimates for Proposition. The constants
are absolute and occur before all progression, shift, sample and arithmetic
function parameters. Dependence on the fixed modulus is confined to the eventual
size assumptions, which are handled separately.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Splitting a prime set by any predicate splits its weighted divisor sum
exactly (Proposition, Part 1).
-/
theorem primeDivisorSum_filter_add_filter_not (P : Finset ℕ) (c : ℕ → ℝ)
    (n : ℤ) (q : ℕ → Prop) [DecidablePred q] :
    primeDivisorSum P c n = primeDivisorSum (P.filter q) c n +
      primeDivisorSum (P.filter fun p => ¬ q p) c n := by
  exact (sum_filter_add_sum_filter_not P q _).symm

/-- All large distinct-prime divisors, including those above `sqrt J`, have the
required uniform variance bound (Proposition, Part 1).
-/
theorem variance_largePrimeBand_le (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (P : Finset ℕ) (c : ℕ → ℝ) {M C N u : ℝ} (hM : 0 ≤ M)
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalMass x - log (log x)| ≤ C)
    (hN : 2 ≤ N) (hu : 0 < u) (hJ : (b : ℝ) - a ≤ 2 * N)
    (hy : 2 ≤ N ^ (1 / u)) (hyJ : N ^ (1 / u) ≤ sqrt ((b : ℝ) - a))
    (hlarge : 3 * N < ((b : ℝ) - a) ^ 2)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime L p)
    (hc : ∀ p ∈ P, |c p| ≤ M) (hlower : ∀ p ∈ P, N ^ (1 / u) < p)
    (hn : ∀ k ∈ Ico a b, (L : ℤ) * k + s ≠ 0)
    (hsize : ∀ k ∈ Ico a b, (((L : ℤ) * k + s).natAbs : ℝ) ≤ 3 * N) :
    (intervalSample a b hab).variance (fun k => primeDivisorSum P c ((L : ℤ) * k + s)) ≤
      2 * M ^ 2 * (log u + 2 * C + 14) := by
  let x := sqrt ((b : ℝ) - a)
  let P₁ := P.filter fun (p : ℕ) => (p : ℝ) ≤ x
  let P₂ := P.filter fun (p : ℕ) => ¬ (p : ℝ) ≤ x
  have hv₁ := variance_primeBand_le a b hab L s P₁ c hM hC hN hu hJ hy hyJ
    (fun p hp => hP p (mem_filter.mp hp).1)
    (fun p hp => hcop p (mem_filter.mp hp).1)
    (fun p hp => hc p (mem_filter.mp hp).1)
    (fun p hp => hlower p (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2)
  have hJ0 : (0 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast sub_nonneg.mpr hab.le
  have hx4 : x ^ 4 = ((b : ℝ) - a) ^ 2 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = ((b : ℝ) - a) ^ 2 := by rw [sq_sqrt hJ0]
  have hv₂ := variance_largePrimeDivisorSum_le (intervalSample a b hab) P₂ c
    (fun k => (L : ℤ) * k + s) hM (by dsimp only [x]; linarith)
    (fun p hp => hP p (mem_filter.mp hp).1)
    (fun p hp => hc p (mem_filter.mp hp).1)
    (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le) hn
    (fun k hk => (hsize k hk).trans_lt (hlarge.trans_eq hx4.symm))
  have heq := (intervalSample a b hab).variance_congr
    (fun k _ => primeDivisorSum_filter_add_filter_not P c ((L : ℤ) * k + s)
      (fun (p : ℕ) => (p : ℝ) ≤ x))
  rw [heq]
  have h := (intervalSample a b hab).variance_add_le
    (fun k => primeDivisorSum P₁ c ((L : ℤ) * k + s))
    (fun k => primeDivisorSum P₂ c ((L : ℤ) * k + s))
  nlinarith

/-- A prime set bounded by `D` has at most `D` elements and at most the Mertens
mass up to `D+3` (Proposition, Part 3).
-/
theorem prime_set_card_and_mass_le (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hbound : ∀ p ∈ P, p ≤ D) :
    P.card ≤ D ∧ (∑ p ∈ P, (1 : ℝ) / p) ≤ primeReciprocalMass ((D : ℝ) + 3) := by
  constructor
  · have hsub : P ⊆ Icc 1 D := fun p hp => mem_Icc.mpr
      ⟨(hP p hp).one_lt.le, hbound p hp⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  · rw [primeReciprocalMass_eq_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hP p hp⟩
      have h : (p : ℝ) ≤ D := by exact_mod_cast hbound p hp
      linarith
    · intro p _ _
      positivity

/-- Valuations of primes at most `D` have variance logarithmic in `log D`, once
the common cutoff error is at most one (Proposition, Part 3).
-/
theorem variance_smallPrimeValuation_sum_le (lo hi : ℤ) (hlt : lo < hi)
    (P : Finset ℕ) (D L : ℕ) (t : ℤ) (c : ℕ → ℝ) (A : ℕ) {M C N : ℝ}
    (hM : 0 ≤ M)
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalMass x - log (log x)| ≤ C)
    (hP : ∀ p ∈ P, p.Prime) (hbound : ∀ p ∈ P, p ≤ D)
    (hL : L ≠ 0) (ht : t ≠ 0) (hc : ∀ p ∈ P, |c p| ≤ M)
    (hn : ∀ k ∈ Ico lo hi, (L : ℤ) * k + t ≠ 0)
    (hsize : ∀ k ∈ Ico lo hi, (((L : ℤ) * k + t).natAbs : ℝ) ≤ 3 * N)
    (hA : 3 * N ≤ (2 : ℝ) ^ A)
    (herr : ((D : ℝ) + 4 * (D : ℝ) ^ 2) * (A : ℝ) ^ 2 / ((hi : ℝ) - lo) ≤ 1) :
    (intervalSample lo hi hlt).variance
        (fun k => ∑ p ∈ P, c p * (primeValuation p ((L : ℤ) * k + t) : ℝ)) ≤
      M ^ 2 * (64 * (log (log ((D : ℝ) + 3)) + C) + 1) := by
  obtain ⟨hcard, hmass⟩ := prime_set_card_and_mass_le P D hP hbound
  have hD3 : (2 : ℝ) ≤ (D : ℝ) + 3 := by
    have := Nat.cast_nonneg (α := ℝ) D
    linarith
  have hMertens := (abs_le.mp (hC ((D : ℝ) + 3) hD3)).2
  have hcut : ∀ k ∈ Ico lo hi, ((L : ℤ) * k + t).natAbs ≤ 2 ^ A := by
    intro k hk
    exact_mod_cast (hsize k hk).trans hA
  have hJ : (0 : ℝ) < (hi : ℝ) - lo := by exact_mod_cast sub_pos.mpr hlt
  have hcard' : (P.card : ℝ) ≤ D := by exact_mod_cast hcard
  have herr' : ((P.card : ℝ) + 4 * (P.card : ℝ) ^ 2) * (A : ℝ) ^ 2 /
      ((hi : ℝ) - lo) ≤ 1 := by
    refine le_trans ?_ herr
    gcongr
  refine (variance_modulus_primeValuation_sum_le lo hi hlt P L t c A hM hP hL ht hc
    hn hcut).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
  linarith

/-- The iterated logarithm appearing in Proposition is nonnegative at
`D+3` for every `D ≥ 2`.
-/
theorem log_log_nat_add_three_nonneg {D : ℕ} (hD : 2 ≤ D) :
    0 ≤ log (log ((D : ℝ) + 3)) := by
  have htwo : (1 : ℝ) / 2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hfour : (1 : ℝ) ≤ log 4 := by
    have heq : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
      norm_num
    linarith
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : (1 : ℝ) ≤ log ((D : ℝ) + 3) :=
    hfour.trans (log_le_log (by norm_num) (by linarith))
  exact log_nonneg hlog

/-- Finite form of Proposition with every eventual size condition explicit.
The constant is absolute and is chosen before the arithmetic function, modulus,
residue, offset, cutoff and sample interval. The final progression theorem only
has to discharge these size conditions uniformly in the residue.
-/
theorem exists_arithmeticRemainder_variance_constant :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧
      ∀ (f : ℕ → ℤ) (D L A : ℕ) (lo hi : ℤ) (hlt : lo < hi) (t : ℤ) (M N u : ℝ),
      IsCompletelyAdditive f → PrimeBound f M → 0 ≤ M → 2 ≤ D → L ≠ 0 → t ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ L → p ≤ D) →
      2 ≤ N → 10 ≤ u → 2 ≤ N ^ (1 / u) →
      N ^ (1 / u) ≤ sqrt ((hi : ℝ) - lo) → (hi : ℝ) - lo ≤ 2 * N →
      3 * N < ((hi : ℝ) - lo) ^ 2 →
      (3 * N) ^ (3 / 4 : ℝ) / ((hi : ℝ) - lo) ≤ 1 →
      3 * N ≤ (2 : ℝ) ^ A →
      ((D : ℝ) + 4 * (D : ℝ) ^ 2) * (A : ℝ) ^ 2 / ((hi : ℝ) - lo) ≤ 1 →
      (∀ k ∈ Ico lo hi, (L : ℤ) * k + t ≠ 0) →
      (∀ k ∈ Ico lo hi, (((L : ℤ) * k + t).natAbs : ℝ) ≤ 3 * N) →
      (intervalSample lo hi hlt).variance
          (fun k => arithmeticRemainder f L (N ^ (1 / u)) ((L : ℤ) * k + t)) ≤
        Cvar * M ^ 2 * (1 + log u + log (log ((D : ℝ) + 3))) := by
  obtain ⟨C, hC1, hC⟩ := exists_abs_primeReciprocalMass_error_le
  obtain ⟨C₂, hC₂1, hC₂⟩ := exists_higherPrimePower_variance_constant
  let Kvar := 100 * (1 + C + C₂)
  have hK64 : 64 ≤ Kvar := by dsimp only [Kvar]; linarith
  have hKconst : 68 * C + 29 + 2 * C₂ ≤ Kvar := by dsimp only [Kvar]; linarith
  refine ⟨3 * Kvar, by linarith, ?_⟩
  intro f D L A lo hi hlt t M N u hf hfM hM hD hL ht hLd hN hu hy hyJ hJ hlarge
    hRankin hA herr hn hsize
  let K := ⌈3 * N⌉₊
  let c := fun p => (f p : ℝ)
  let P₁ := K.primesLE.filter fun (p : ℕ) => N ^ (1 / u) < p ∧ ¬ p ∣ L
  let P₂ := K.primesLE.filter fun (p : ℕ) => ¬ p ∣ L
  let P₃ := K.primesLE.filter fun (p : ℕ) => p ∣ L
  let X₁ := fun k => primeDivisorSum P₁ c ((L : ℤ) * k + t)
  let X₂ := fun k => ∑ p ∈ P₂, c p * (higherPrimeValuation p ((L : ℤ) * k + t) : ℝ)
  let X₃ := fun k => ∑ p ∈ P₃, c p * (primeValuation p ((L : ℤ) * k + t) : ℝ)
  let S := intervalSample lo hi hlt
  have hprim (p : ℕ) (hp : p ∈ K.primesLE) : p.Prime := Nat.prime_of_mem_primesLE hp
  have hcop (p : ℕ) (hp : p ∈ K.primesLE) (hnot : ¬ p ∣ L) : Nat.Coprime L p :=
    ((hprim p hp).coprime_iff_not_dvd.mpr hnot).symm
  have hv₁ : S.variance X₁ ≤ 2 * M ^ 2 * (log u + 2 * C + 14) :=
    variance_largePrimeBand_le lo hi hlt L t P₁ c hM hC hN (by linarith) hJ hy hyJ hlarge
      (fun p hp => hprim p (mem_filter.mp hp).1)
      (fun p hp => hcop p (mem_filter.mp hp).1 (mem_filter.mp hp).2.2)
      (fun p hp => hfM p (hprim p (mem_filter.mp hp).1))
      (fun p hp => (mem_filter.mp hp).2.1) hn hsize
  have hv₂ : S.variance X₂ ≤ 2 * C₂ * M ^ 2 := by
    have h := hC₂ lo hi hlt L t P₂ c M (3 * N) hM (by linarith)
      (fun p hp => hprim p (mem_filter.mp hp).1)
      (fun p hp => hcop p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      (fun p hp => hfM p (hprim p (mem_filter.mp hp).1)) hn hsize
    have hC₂0 : 0 ≤ C₂ * M ^ 2 := by positivity
    calc S.variance X₂ ≤ C₂ * M ^ 2 * (1 + (3 * N) ^ (3 / 4 : ℝ) /
        ((hi : ℝ) - lo)) := h
      _ ≤ C₂ * M ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hC₂0
      _ = 2 * C₂ * M ^ 2 := by ring
  have hv₃ : S.variance X₃ ≤ M ^ 2 * (64 * (log (log ((D : ℝ) + 3)) + C) + 1) :=
    variance_smallPrimeValuation_sum_le lo hi hlt P₃ D L t c A hM hC
      (fun p hp => hprim p (mem_filter.mp hp).1)
      (fun p hp => hLd p (hprim p (mem_filter.mp hp).1) (mem_filter.mp hp).2)
      hL ht (fun p hp => hfM p (hprim p (mem_filter.mp hp).1)) hn hsize hA herr
  have hyK : N ^ (1 / u) ≤ K := by
    have hxN : sqrt ((hi : ℝ) - lo) ≤ N :=
      sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact (hyJ.trans hxN).trans ((by linarith : N ≤ 3 * N).trans (Nat.le_ceil _))
  have heq := S.variance_congr (fun k hk =>
    arithmeticRemainder_eq_three_parts hf L K (N ^ (1 / u)) ((L : ℤ) * k + t) (hn k hk)
      (by exact_mod_cast (hsize k hk).trans (Nat.le_ceil (3 * N))) (by linarith) hyK)
  rw [heq]
  have htotal : S.variance (fun k => X₁ k + X₂ k + X₃ k) ≤
      3 * M ^ 2 * (2 * log u + 64 * log (log ((D : ℝ) + 3)) +
        (68 * C + 29 + 2 * C₂)) := by
    refine (S.variance_add_add_le X₁ X₂ X₃).trans ?_
    nlinarith
  have hlogu : 0 ≤ log u := log_nonneg (by linarith)
  have hlogD := log_log_nat_add_three_nonneg hD
  have hcoef : 2 * log u + 64 * log (log ((D : ℝ) + 3)) +
      (68 * C + 29 + 2 * C₂) ≤ Kvar * (1 + log u + log (log ((D : ℝ) + 3))) := by
    have h₁ := mul_nonneg (show 0 ≤ Kvar - 2 by linarith) hlogu
    have h₂ := mul_nonneg (show 0 ≤ Kvar - 64 by linarith) hlogD
    nlinarith
  exact htotal.trans ((mul_le_mul_of_nonneg_left hcoef (by positivity)).trans_eq (by ring))

end LambertDigits.Averages

import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseEuler
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandCRT

/-! # Real cutoffs in the prime-model product

The Euler-product limit in Lemma is transported to the exact finite
prime family used by Lemma. The real cutoff is allowed to tend to infinity
along any path; nonprimes and excluded prime divisors are neutral factors.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- The finite independent prime model agrees with the padded natural-index
Euler product, including the endpoint prime at the cutoff.
-/
theorem prod_bandPrimes_primePhase_eq (b : ℕ → ℝ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) :
    (∏ p : bandPrimes y L, uniformMean (primePhase (p : ℕ) b (f p : ℝ))) =
      ∏ p ∈ range (⌊y⌋₊ + 1), primePhaseEulerFactor b f L p := by
  classical
  calc
    (∏ p : bandPrimes y L, uniformMean (primePhase (p : ℕ) b (f p : ℝ))) =
        ∏ p : bandPrimes y L, primePhaseEulerFactor b f L p := by
      apply prod_congr rfl
      intro p _
      exact (primePhaseEulerFactor_of_prime b f L p (prime_of_mem_bandPrimes p.property)
        (mem_filter.mp p.property).2).symm
    _ = ∏ p ∈ bandPrimes y L, primePhaseEulerFactor b f L p := prod_coe_sort _ _
    _ = ∏ p ∈ range (⌊y⌋₊ + 1), primePhaseEulerFactor b f L p := by
      apply prod_subset
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_iff.mpr
          (Nat.le_of_mem_primesLE (mem_filter.mp hp).1))
      · intro p hp hnot
        have hbad : ¬(p.Prime ∧ ¬p ∣ L) := by
          rintro ⟨hprime, hdiv⟩
          apply hnot
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
            ⟨Nat.lt_succ_iff.mp (mem_range.mp hp), hprime⟩, hdiv⟩
        simp [primePhaseEulerFactor, hbad]

/-- The exact independent prime model tends to zero as its real cutoff grows
(Lemma, analytic part).
-/
theorem tendsto_prod_bandPrimes_primePhase_zero {b : ℕ → ℝ} (hb : Summable b)
    (M : ℝ) (r₀ : ℕ) (hb₀ : b r₀ ≠ 0) (hsmall : M * |b r₀| < 1)
    (f : ℕ → ℤ) (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M)
    (hdiv : HasDivergentActivePrimes f) (L : ℕ) (hL : 0 < L) :
    Tendsto (fun y : ℝ => ∏ p : bandPrimes y L,
      uniformMean (primePhase (p : ℕ) b (f p : ℝ))) atTop (𝓝 0) := by
  have hcut : Tendsto (fun y : ℝ => ⌊y⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  simpa only [Function.comp_def, ← prod_bandPrimes_primePhase_eq] using
    (tendsto_primePhaseEulerProduct_zero hb M r₀ hb₀ hsmall f hf hdiv L hL).comp hcut

end LambertDigits.Averages

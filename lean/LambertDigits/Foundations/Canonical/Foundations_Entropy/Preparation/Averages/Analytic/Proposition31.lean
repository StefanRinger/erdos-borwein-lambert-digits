import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.AsymptoticParameters
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.RemainderVariance
import Mathlib.NumberTheory.Chebyshev

/-! # Proposition: uniform single-site remainder variance

The finite three-part variance bound and the common large-cutoff parameters now
apply to the exact progression sample of the paper. The absolute constant is
chosen before all arithmetic data. The cutoff threshold is uniform in the
residue and in every allowed shift, and may also be chosen independently of the
arithmetic function and its prime bound.
-/

open Filter Real

namespace LambertDigits.Averages

/-- Uniform progression form of the remainder variance bound, for any positive
modulus whose prime divisors are at most `D`. The common threshold precedes the
arithmetic function, residue and offset.
-/
theorem exists_uniform_progression_remainder_variance :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧ ∀ (D L : ℕ) (u : ℝ),
      2 ≤ D → (hL : 0 < L) → (∀ p : ℕ, p.Prime → p ∣ L → p ≤ D) → 10 ≤ u →
      ∃ N₁ : ℝ, 2 * (L : ℝ) ≤ N₁ ∧
        ∀ (N : ℝ) (hN : 2 * (L : ℝ) ≤ N), N₁ ≤ N →
        ∀ (f : ℕ → ℤ) (M : ℝ), IsCompletelyAdditive f → PrimeBound f M →
        ∀ (s r : ℤ), 0 ≤ s → 1 ≤ r → (r : ℝ) ≤ sqrt N / 10 →
        (progressionSample N L s hL hN).variance
            (fun n => arithmeticRemainder f L (N ^ (1 / u)) (n + r)) ≤
          Cvar * M ^ 2 * (1 + log u + log (log ((D : ℝ) + 3))) := by
  obtain ⟨Cvar, hCvar, hvar⟩ := exists_arithmeticRemainder_variance_constant
  refine ⟨Cvar, hCvar, ?_⟩
  intro D L u hD hL hLd hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_variance_parameters hL D hu)
  refine ⟨max N₀ (2 * L), le_max_right _ _, ?_⟩
  intro N hN hcut f M hf hfM s r hs hr hrN
  have hparameters := hN₀ N ((le_max_left _ _).trans hcut)
  have hlength := progression_length_bounds hL hN s
  obtain ⟨hy, hyJ, hlarge, hRankin, herr, hA⟩ := hparameters.2.2 _ hlength.1
  have hJ : (progressionStop N L s : ℝ) - progressionStart N L s ≤ 2 * N := by
    refine hlength.2.trans (div_le_self (by linarith : 0 ≤ 2 * N) ?_)
    exact_mod_cast hL
  have hM : 0 ≤ M := (abs_nonneg (f 2 : ℝ)).trans (hfM 2 Nat.prime_two)
  have ht : s + r ≠ 0 := by omega
  have hpositive : ∀ k ∈ progressionIndices N L s, (L : ℤ) * k + (s + r) ≠ 0 := by
    intro k hk
    have h := (progression_shift_bounds hL hparameters.2.1 s r hr hrN hk).1.ne'
    simpa only [add_assoc] using h
  have hsize : ∀ k ∈ progressionIndices N L s,
      (((L : ℤ) * k + (s + r)).natAbs : ℝ) ≤ 3 * N := by
    intro k hk
    simpa only [add_assoc] using
      (progression_shift_bounds hL hparameters.2.1 s r hr hrN hk).2
  rw [progressionSample_variance_eq]
  simpa only [add_assoc] using hvar f D L (binaryCutoff N)
    (progressionStart N L s) (progressionStop N L s) (progressionStart_lt_stop hL hN s)
    (s + r) M N u hf hfM hM hD hL.ne' ht hLd hparameters.2.1 hu hy hyJ hJ hlarge
    hRankin hA herr hpositive hsize

/-- Proposition (Uniform single-site variance), with the exact progression
`N<n≤2N`, modulus `lcm(1,…,D)`, completely additive function and remainder from
the paper. The proof argument `hN` only makes the nonempty finite sample well
formed: the returned threshold satisfies `2L≤N₁`, so it is automatic for every
`N≥N₁`. The absolute constant is independent of every arithmetic parameter.
-/
theorem proposition_3_1 :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧ ∀ (f : ℕ → ℤ) (M : ℝ),
      IsCompletelyAdditive f → PrimeBound f M → ∀ (D : ℕ), 2 ≤ D →
      ∀ (u : ℝ), 10 ≤ u →
      ∃ N₁ : ℝ, 2 * (Nat.lcmUpto D : ℝ) ≤ N₁ ∧
        ∀ (N : ℝ) (hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N), N₁ ≤ N →
        ∀ (s r : ℤ), 0 ≤ s → s < (Nat.lcmUpto D : ℤ) →
        1 ≤ r → (r : ℝ) ≤ sqrt N / 10 →
        (progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN).variance
            (fun n => arithmeticRemainder f (Nat.lcmUpto D) (N ^ (1 / u)) (n + r)) ≤
          Cvar * M ^ 2 * (1 + log u + log (log ((D : ℝ) + 3))) := by
  obtain ⟨Cvar, hCvar, hvar⟩ := exists_uniform_progression_remainder_variance
  refine ⟨Cvar, hCvar, ?_⟩
  intro f M hf hfM D hD u hu
  have hLd : ∀ p : ℕ, p.Prime → p ∣ Nat.lcmUpto D → p ≤ D := by
    intro p hp hdiv
    have hmem := hp.mem_primeFactors hdiv (Nat.lcmUpto_ne_zero D)
    rw [Nat.primeFactors_lcmUpto] at hmem
    exact Nat.le_of_mem_primesLE hmem
  obtain ⟨N₁, hN₁, hbound⟩ := hvar D (Nat.lcmUpto D) u hD (Nat.lcmUpto_pos D) hLd hu
  refine ⟨N₁, hN₁, ?_⟩
  intro N hN hcut s r hs _ hr hrN
  exact hbound N hN hcut f M hf hfM s r hs hr hrN

end LambertDigits.Averages

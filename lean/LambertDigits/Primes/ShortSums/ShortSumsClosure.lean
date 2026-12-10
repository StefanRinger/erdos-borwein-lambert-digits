import LambertDigits.Primes.ShortSums.ShortSumsProduct
import LambertDigits.Primes.ShortSums.ShortSumsRoot

/-!
# Numerical conclusion of the Korobov parameter choice

A single final constant is first assigned to the mean-value constant
`A` and the absolute Fourier constant `C₀`. The bounds then hold uniformly
for every N,t and Taylor center v in the contract.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The complete numerical passage from the two finite Korobov
mean values to the normalized Taylor double-sum contract. -/
theorem normalized_taylor_double_sums_of_korobov
    (hM : vinogradovMean) (hK : korobovPolynomialSums) :
    normalizedTaylorDoubleSums := by
  obtain ⟨A, hA, hM⟩ := hM
  obtain ⟨C₀, hC, hK⟩ := hK
  refine ⟨Real.exp (A + C₀ + 100), Real.exp_pos _, ?_⟩
  intro N hN t ht
  dsimp only
  intro v hvlo hvhi
  let Λ := Real.log t / Real.log (N : ℝ)
  let k := shortSumsDegree Λ
  let m := shortSumsLength N
  let r := shortSumsMomentDegree k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ht0 : 0 < t := by linarith
  have hv0 : 0 < v := by linarith
  have hΛ : 1 ≤ Λ := logarithmic_heights_ratio_ge_one hN ht
  have hk5 : 5 ≤ k := (short_sums_degree_bounds hΛ).1
  have hm1 : 1 ≤ m := (short_sums_length_bounds hN).1
  have hmlower : (N : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ m := (short_sums_length_bounds hN).2.1
  have hmupper : (m : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := (short_sums_length_bounds hN).2.2
  have hr1 : 1 ≤ r := short_sums_moment_degree_pos (by omega)
  have hmoment := hM k m (by omega) hm1
  have hkorobov := hK k m r r (by omega) hm1 hr1 hr1
    (taylorGamma k t v) (fun j => taylorGamma_ne_zero ht0.ne' hv0 j)
  have hproduct := korobov_factors_product_taylor_bound
    (m := m) (r := r) (s := r) hN1 hΛ hm1 hr1 hr1 hvlo hvhi hmlower
  have htEq : (N : ℝ) ^ Λ = t := rpow_log_ratio hNgt ht0
  rw [htEq] at hproduct
  have hW0 : 0 ≤ ∏ j : Fin k, korobovFactor m r r (taylorGamma k t v) j :=
    Finset.prod_nonneg (fun j _ => short_sums_korobov_factor_nonneg m r r _ j)
  have hpower := short_sums_algebraic_power_bound hN1 hΛ hm1 hC hmupper
    (Nat.cast_nonneg (vinogradovCount r k m)) hW0 hmoment hproduct hkorobov
  rw [short_sums_double_root_exponent] at hpower
  have hmexp : 4 * (shortSumsMomentDegree (shortSumsDegree Λ)) ^ 2 =
      400 * (shortSumsDegree Λ) ^ 4 := by
    simp only [shortSumsMomentDegree]
    ring
  rw [hmexp] at hpower
  have hbound := short_sums_norm_of_power_bound
    (norm_nonneg (korobovDoubleSum k m (taylorGamma k t v)))
    hN1 hΛ hm1 hA hC hpower
  unfold taylorGamma logTaylorCoeff at hbound
  simpa only [k, m, Λ, shortSumsDegree, shortSumsLength] using hbound

#print axioms normalized_taylor_double_sums_of_korobov

end LambertDigits.Primes.ShortSums

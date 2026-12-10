import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseContraction
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Resonance
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Examples

/-! # Euler products of local phase means

The contraction of Lemma is only needed above a fixed threshold. Removing
those finitely many primes, including the prime divisors of the progression
modulus, preserves divergence of the active reciprocal-prime series.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- One Euler factor from Lemma, with nonprimes and divisors of the
progression modulus assigned the neutral value one.
-/
noncomputable def primePhaseEulerFactor (b : ℕ → ℝ) (f : ℕ → ℤ) (L p : ℕ) : ℂ :=
  if hp : p.Prime ∧ ¬p ∣ L then
    let : NeZero p := ⟨hp.1.ne_zero⟩
    uniformMean (primePhase p b (f p : ℝ))
  else 1

/-- At an allowed prime, the Euler factor is exactly the local residue mean.
-/
theorem primePhaseEulerFactor_of_prime (b : ℕ → ℝ) (f : ℕ → ℤ) (L p : ℕ)
    [NeZero p] (hp : p.Prime) (hL : ¬p ∣ L) :
    primePhaseEulerFactor b f L p = uniformMean (primePhase p b (f p : ℝ)) := by
  simp [primePhaseEulerFactor, hp, hL]

/-- Every Euler factor has norm at most one.
-/
theorem norm_primePhaseEulerFactor_le_one (b : ℕ → ℝ) (f : ℕ → ℤ) (L p : ℕ) :
    ‖primePhaseEulerFactor b f L p‖ ≤ 1 := by
  unfold primePhaseEulerFactor
  split_ifs with hp
  · let : NeZero p := ⟨hp.1.ne_zero⟩
    exact norm_uniformMean_primePhase_le_one p b (f p : ℝ)
  · simp

/-- A positive multiple of the active-prime reciprocal series remains
nonsummable after any finite initial range and all divisors of a fixed positive
modulus have been discarded.
-/
theorem not_summable_truncated_activePrimeReciprocals (f : ℕ → ℤ)
    (hdiv : HasDivergentActivePrimes f) (c : ℝ) (hc : 0 < c) (P L : ℕ) :
    ¬ Summable (fun p => if P ≤ p ∧ L < p then c * activePrimeReciprocals f p else 0) := by
  have heq : (fun p => if P ≤ p ∧ L < p then c * activePrimeReciprocals f p else 0)
      =ᶠ[cofinite] (fun p => c * activePrimeReciprocals f p) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop P, eventually_gt_atTop L] with p hp hL
    exact if_pos ⟨hp, hL⟩
  intro h
  exact hdiv ((summable_mul_left_iff hc.ne').mp ((summable_congr_cofinite heq).mp h))

/-- The Euler product tends to zero under the paper's active-prime divergence
hypothesis, once a summable sequence has one small nonzero coefficient. This is
the analytic part of Lemma; the subwindow coefficient calculation supplies
the remaining coefficient hypotheses.
-/
theorem tendsto_primePhaseEulerProduct_zero {b : ℕ → ℝ} (hb : Summable b)
    (M : ℝ) (r₀ : ℕ) (hb₀ : b r₀ ≠ 0) (hsmall : M * |b r₀| < 1)
    (f : ℕ → ℤ) (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M)
    (hdiv : HasDivergentActivePrimes f) (L : ℕ) (hL : 0 < L) :
    Tendsto (fun n => ∏ p ∈ range n, primePhaseEulerFactor b f L p) atTop (𝓝 0) := by
  obtain ⟨c, hc, P, hcontraction⟩ :=
    exists_uniform_primePhase_contraction hb M r₀ hb₀ hsmall
  let a : ℕ → ℝ := fun p =>
    if P ≤ p ∧ L < p then c * activePrimeReciprocals f p else 0
  apply tendsto_prod_range_zero_of_nonsummable_defect _ a
  · intro p
    dsimp [a, activePrimeReciprocals, Set.indicator]
    split_ifs <;> positivity
  · exact not_summable_truncated_activePrimeReciprocals f hdiv c hc P L
  · intro p
    by_cases hlarge : P ≤ p ∧ L < p
    · by_cases hactive : p.Prime ∧ f p ≠ 0
      · let : NeZero p := ⟨hactive.1.ne_zero⟩
        have hnotdvd : ¬p ∣ L := fun h => (not_le_of_gt hlarge.2) (Nat.le_of_dvd hL h)
        have ha : a p = c / p := by
          simp [a, hlarge, activePrimeReciprocals, Set.indicator, hactive, div_eq_mul_inv]
        rw [ha, primePhaseEulerFactor_of_prime b f L p hactive.1 hnotdvd]
        exact hcontraction p hlarge.1 (f p) hactive.2 (hf p hactive.1)
      · have ha : a p = 0 := by
          simp [a, hlarge, activePrimeReciprocals, Set.indicator, hactive]
        rw [ha, sub_zero]
        exact norm_primePhaseEulerFactor_le_one b f L p
    · rw [show a p = 0 from if_neg hlarge, sub_zero]
      exact norm_primePhaseEulerFactor_le_one b f L p

end LambertDigits.Averages

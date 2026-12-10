import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseNonvanishing
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseCutoff

/-! # The nonresonant subwindow Euler product

This is Lemma for the actual corner coefficients. Summability, the
absolute-mass budget and the small nonzero coefficient are all discharged
by the concrete subwindow construction.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- The independent prime-model characteristic function for the actual
subwindow coefficients.
-/
noncomputable def subwindowPrimeModel {D W ℓ : ℕ} (B : ℕ) (s : ℤ)
    (a : SubwindowCorner D W ℓ → ℤ) (f : ℕ → ℤ) (L : ℕ) (y : ℝ) : ℂ :=
  ∏ p : bandPrimes y L,
    uniformMean (primePhase (p : ℕ) (subwindowPhaseCoefficient (B : ℝ) s a) (f p : ℝ))

/-- **Lemma.** Every nonresonant subwindow frequency has independent
prime-model characteristic function tending to zero. The coefficient sequence
is the actual one; no summability or nonvanishing assumptions about an abstract
replacement remain.
-/
theorem tendsto_subwindowPrimeModel_zero {D W ℓ B L : ℕ}
    (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ) (hL : 0 < L) (hdL : ∀ d : Fin D, d.val + 1 ∣ L)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ)
    (ha : ∃ d, subwindowPhasePolynomial B a d ≠ 0)
    (f : ℕ → ℤ) (M : ℝ) (hf : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M)
    (hdiv : HasDivergentActivePrimes f) :
    Tendsto (subwindowPrimeModel B s a f L) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := ha
  obtain ⟨r, _, hr, hsmall⟩ := exists_small_nonzero_subwindowPhaseCoefficient
    hB hℓ hL hdL s a d hd (1 / (|M| + 1)) (by positivity)
  have hden : 0 < |M| + 1 := by positivity
  have hmul := (lt_div_iff₀ hden).mp hsmall
  have hM : M * |subwindowPhaseCoefficient (B : ℝ) s a r| < 1 := by
    have hle := mul_le_mul_of_nonneg_right (le_abs_self M)
      (abs_nonneg (subwindowPhaseCoefficient (B : ℝ) s a r))
    nlinarith [abs_nonneg (subwindowPhaseCoefficient (B : ℝ) s a r)]
  exact tendsto_prod_bandPrimes_primePhase_zero (summable_subwindowPhaseCoefficient hB s a)
    M r hr hM f hf hdiv L hL

/-- The local phase has residue `L¹` defect at most `2π|c|` times the total
coefficient mass (Lemma input in Proposition).
-/
theorem sum_norm_primePhase_sub_one_le (p : ℕ) [NeZero p] {b : ℕ → ℝ}
    (hb : Summable b) (c : ℝ) :
    (∑ v : ZMod p, ‖primePhase p b c v - 1‖) ≤
      2 * Real.pi * |c| * ∑' r, |b r| := by
  calc
    (∑ v : ZMod p, ‖primePhase p b c v - 1‖)
        ≤ ∑ v : ZMod p, 2 * Real.pi * |c| * |residuePhaseSum p b v| := by
      apply sum_le_sum
      intro v _
      have h := norm_phaseChar_sub_le (c * residuePhaseSum p b v) 0
      simpa only [primePhase, phaseChar_zero, sub_zero, abs_mul, mul_assoc] using h
    _ = 2 * Real.pi * |c| * ∑ v : ZMod p, |residuePhaseSum p b v| := (mul_sum _ _ _).symm
    _ ≤ 2 * Real.pi * |c| * ∑' r, |b r| :=
      mul_le_mul_of_nonneg_left (sum_abs_residuePhaseSum_le p hb) (by positivity)

/-- The actual local phases satisfy the paper's residue budget `G=2π M T F`,
with no dependence on the progression modulus or sample size.
-/
theorem sum_norm_subwindowPrimePhase_sub_one_le {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (F M : ℝ)
    (ha : ∀ c, |(a c : ℝ)| ≤ F) (p : ℕ) [NeZero p] (m : ℤ)
    (hm : |(m : ℝ)| ≤ M) :
    (∑ v : ZMod p,
      ‖primePhase p (subwindowPhaseCoefficient (B : ℝ) s a) (m : ℝ) v - 1‖) ≤
        2 * Real.pi * M * subwindowCornerCount D W ℓ * F := by
  have hM : 0 ≤ M := (abs_nonneg (m : ℝ)).trans hm
  calc
    (∑ v : ZMod p,
        ‖primePhase p (subwindowPhaseCoefficient (B : ℝ) s a) (m : ℝ) v - 1‖)
        ≤ 2 * Real.pi * |(m : ℝ)| * ∑' r,
          |subwindowPhaseCoefficient (B : ℝ) s a r| :=
      sum_norm_primePhase_sub_one_le p (summable_subwindowPhaseCoefficient hB s a) (m : ℝ)
    _ ≤ 2 * Real.pi * M * ∑' r, |subwindowPhaseCoefficient (B : ℝ) s a r| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (tsum_nonneg (fun _ => abs_nonneg _))
    _ ≤ 2 * Real.pi * M * ((subwindowCornerCount D W ℓ : ℝ) * F) :=
      mul_le_mul_of_nonneg_left (tsum_abs_subwindowPhaseCoefficient_le_card_mul hB s a F ha)
        (by positivity)
    _ = _ := by ring

end LambertDigits.Averages

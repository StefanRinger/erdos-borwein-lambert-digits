import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveTheorem
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTable
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveDeficit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.CompanionTransfer
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.PrimeSeries

/-!
# Ordinary normality of additive digit series

The exact octave inequality and multiplication-table estimate give maximal
entropy on every large dyadic scale. The abstract octave theorem yields the
unchanged ordinary-normality predicate, and the actual companion correction
transfers the conclusion to arithmetic additive functions.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The exact octave density itself tends to zero. -/
theorem tendsto_octaveDensity : Tendsto octaveDensity atTop (𝓝 0) :=
  tendsto_nonneg_of_mul_loglog octaveDensity_nonneg tendsto_octaveDensity_mul_loglog

/-- Every fixed-word deficit in the octave inequality tends to zero. -/
theorem tendsto_octaveDeficit (C : ℝ) (r : ℕ) :
    Tendsto (fun D : ℕ => C *
      (octaveDensity D * (1 + log (log D)) + (1 + r) / log D)) atTop (𝓝 0) :=
  tendsto_loglog_density_deficit octaveDensity_nonneg
    tendsto_octaveDensity_mul_loglog C r

/-- The arithmetic octave estimate satisfies the abstract full-entropy hypothesis.
The divisor parameter is chosen only after the word length and tolerance. -/
theorem IsCompletelyAdditive.hasOctaveMaxEntropy {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM : 0 ≤ M) (hfM : PrimeBound f M) (hdiv : HasDivergentActivePrimes f) :
    HasOctaveMaxEntropy B (additiveSeries B f) := by
  intro r hr ε hε
  obtain ⟨C, _hC, hlarge⟩ := octave_tomography hB hM
  have hsmall := (tendsto_octaveDeficit C r).eventually (gt_mem_nhds hε)
  obtain ⟨D, hgood, hsmallD⟩ := (hlarge.and hsmall).exists
  obtain ⟨hD, hw0, hwmin, hsum, hineq⟩ := hgood
  refine ⟨D, hD, octaveWeight B D, hw0, hwmin, hsum, ?_⟩
  filter_upwards [hineq f hf hfM hdiv r hr] with N hN
  exact (sub_le_sub_left hsmallD.le 1).trans hN

/-- Completely additive digit series have full entropy on every large real scale. -/
theorem IsCompletelyAdditive.tendsto_dyadicEntropy {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM : 0 ≤ M) (hfM : PrimeBound f M) (hdiv : HasDivergentActivePrimes f)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun N : ℝ => blockEntropy B r (dyadicFreq B r (additiveSeries B f) N))
      atTop (𝓝 (r * logb 2 B)) :=
  (hf.hasOctaveMaxEntropy hB hM hfM hdiv).tendsto_blockEntropy hB r hr

/-- Ordinary normality for completely additive functions with bounded prime values. -/
theorem IsCompletelyAdditive.isNormal {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM : 0 ≤ M) (hfM : PrimeBound f M) (hdiv : HasDivergentActivePrimes f) :
    PrimeGapNormality.BFree.IsNormal B (additiveSeries B f) :=
  (hf.hasOctaveMaxEntropy hB hM hfM hdiv).isNormal hB

/-- The genuine companion correction preserves full dyadic entropy for additive series. -/
theorem IsArithmeticAdditive.tendsto_dyadicEntropy {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {B : ℕ} (hB : 2 ≤ B) {M : ℝ}
    (hM : 0 ≤ M) (hfM : PrimePowerBound f M) (hdiv : HasDivergentActivePrimes f)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun N : ℝ => blockEntropy B r (dyadicFreq B r (additiveSeries B f) N))
      atTop (𝓝 (r * logb 2 B)) :=
  tendsto_dyadicEntropy_of_companion hf hM hfM hB
    (IsCompletelyAdditive.tendsto_dyadicEntropy (additiveCompanion_isCompletelyAdditive f) hB hM
      (additiveCompanion_primeBound hfM)
      ((hasDivergentActivePrimes_additiveCompanion_iff f).mpr hdiv)) r hr

/-- **Ordinary-normality addendum, additive endpoint.** The conclusion is the
original ordinary-normality predicate, over all natural prefix lengths. -/
theorem additiveSeries_isNormal {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    {B : ℕ} (hB : 2 ≤ B) {M : ℝ} (hM : 0 ≤ M) (hfM : PrimePowerBound f M)
    (hdiv : HasDivergentActivePrimes f) :
    PrimeGapNormality.BFree.IsNormal B (additiveSeries B f) :=
  isNormal_of_tendsto_dyadicEntropy hB (additiveSeries B f)
    (hf.tendsto_dyadicEntropy hB hM hfM hdiv)

/-- **Ordinary-normality addendum, Omega endpoint.** The exact prime-factor
counting series is normal in every integer base at least two. -/
theorem isNormal_bigOmegaSeries {B : ℕ} (hB : 2 ≤ B) :
    PrimeGapNormality.BFree.IsNormal B (bigOmegaSeries B) :=
  bigOmega_isCompletelyAdditive.isNormal hB (by norm_num : (0 : ℝ) ≤ 1)
    bigOmega_primeBound bigOmega_hasDivergentActivePrimes

/-- **Ordinary-normality addendum, little-omega endpoint.** The exact distinct
prime-factor counting series is normal in every integer base at least two. -/
theorem isNormal_littleOmegaSeries {B : ℕ} (hB : 2 ≤ B) :
    PrimeGapNormality.BFree.IsNormal B (littleOmegaSeries B) :=
  additiveSeries_isNormal littleOmega_isArithmeticAdditive hB
    (by norm_num : (0 : ℝ) ≤ 1) littleOmega_primePowerBound
      littleOmega_hasDivergentActivePrimes

/-- **Ordinary-normality addendum, sharp prime Lambert criterion.** Ordinary
normality is equivalent to divergence of the original reciprocal-prime series. -/
theorem primeLambert_isNormal_iff {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    PrimeGapNormality.BFree.IsNormal B (primeLambert B P) ↔
      ¬ Summable (P.indicator fun p : ℕ => (1 : ℝ) / p) := by
  constructor
  · intro hnormal hsum
    exact theorem_1_3_not_normal hB P hP hsum hnormal
  · intro hdiv
    rw [primeLambert_eq_littleOmegaOnSeries hB P hP]
    exact additiveSeries_isNormal (littleOmegaOn_isArithmeticAdditive P) hB
      zero_le_one (littleOmegaOn_primePowerBound P)
        (littleOmegaOn_hasDivergentActivePrimes P hP hdiv)

end LambertDigits.Averages

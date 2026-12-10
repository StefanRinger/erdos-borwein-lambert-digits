import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveToNormal
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Transfer

/-!
# Ordinary normality and the additive companion

The existing one-scale entropy comparison transfers full dyadic entropy
across a summand whose dyadic entropy rate vanishes. The Lambert bridge
then applies this result to the actual difference between an additive
series and its completely additive companion.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- A zero-entropy correction preserves full entropy at every dyadic scale.
The comparison length is fixed before the real scale tends to infinity. -/
theorem tendsto_dyadicEntropy_of_add_zeroEntropy {B : ℕ} (hB : 2 ≤ B)
    (α β : ℝ)
    (hsum : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℝ => blockEntropy B R (dyadicFreq B R (α + β) N)) atTop
        (𝓝 (R * logb 2 B)))
    (hzero : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R β N) ≤ ε * R)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun N : ℝ => blockEntropy B r (dyadicFreq B r α N)) atTop
      (𝓝 (r * logb 2 B)) := by
  let cap : ℝ := r * logb 2 B
  have hcap : 0 < cap := wordCapacity_pos hB hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε / (16 * cap)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hrR, hshort, hcarry, hz⟩ :=
    exists_zeroEntropy_comparison_length hB β hzero r hr hη
  have hpoint := eventually_dyadic_entropy_transfer hB hr hrR α β hη hshort hcarry hz
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hscale : (r : ℝ) / R * (R * logb 2 B) = cap := by
    dsimp [cap]
    field_simp
  have hscaled :
      Tendsto (fun N : ℝ =>
        (r : ℝ) / R * blockEntropy B R (dyadicFreq B R (α + β) N))
        atTop (𝓝 cap) := by
    simpa only [hscale] using (hsum R (by omega)).const_mul ((r : ℝ) / R)
  have herror : 4 * η * cap = ε / 4 := by
    rw [show 4 * η * cap = 4 * (η * cap) by ring]
    dsimp [η]
    rw [← div_div, div_mul_cancel₀ _ hcap.ne']
    ring
  have hbelow : cap - ε / 4 < cap := by linarith
  filter_upwards [hpoint, hscaled.eventually (lt_mem_nhds hbelow),
    eventually_ge_atTop (1 : ℝ)] with N hcomp hlower hN
  change (r : ℝ) / R * blockEntropy B R (dyadicFreq B R (α + β) N) ≤
    blockEntropy B r (dyadicFreq B r α N) + 4 * η * cap at hcomp
  rw [herror] at hcomp
  have hupper := blockEntropy_dyadicFreq_le (by omega : 0 < B) r α N hN
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
  change -(blockEntropy B r (dyadicFreq B r α N) - cap) < ε
  linarith

/-- Full dyadic entropy of a sum and zero entropy rate of its correction
imply ordinary normality of the remaining summand. -/
theorem isNormal_of_add_zeroEntropy {B : ℕ} (hB : 2 ≤ B) (α β : ℝ)
    (hsum : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℝ => blockEntropy B R (dyadicFreq B R (α + β) N)) atTop
        (𝓝 (R * logb 2 B)))
    (hzero : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R β N) ≤ ε * R) :
    PrimeGapNormality.BFree.IsNormal B α :=
  isNormal_of_tendsto_dyadicEntropy hB α
    (tendsto_dyadicEntropy_of_add_zeroEntropy hB α β hsum hzero)

/-- The faithful additive-companion bridge for full dyadic entropy.
The correction is the actual difference of the two convergent series. -/
theorem tendsto_dyadicEntropy_of_companion {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : PrimePowerBound f M) {B : ℕ} (hB : 2 ≤ B)
    (hstar : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℝ => blockEntropy B R
        (dyadicFreq B R (additiveSeries B (additiveCompanion f)) N)) atTop
        (𝓝 (R * logb 2 B)))
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun N : ℝ => blockEntropy B r (dyadicFreq B r (additiveSeries B f) N))
      atTop (𝓝 (r * logb 2 B)) := by
  apply tendsto_dyadicEntropy_of_add_zeroEntropy hB (additiveSeries B f)
    (additiveSeries B (additiveCompanion f) - additiveSeries B f)
  · simpa only [add_sub_cancel] using hstar
  · exact companionDifference_zeroEntropy_dyadic hf hM0 hM hB
  · exact hr

/-- Once full dyadic entropy is known for the completely additive companion,
the original additive series is ordinarily normal in the unchanged definition. -/
theorem isNormal_of_companion_dyadicEntropy {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : PrimePowerBound f M) {B : ℕ} (hB : 2 ≤ B)
    (hstar : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℝ => blockEntropy B R
        (dyadicFreq B R (additiveSeries B (additiveCompanion f)) N)) atTop
        (𝓝 (R * logb 2 B))) :
    PrimeGapNormality.BFree.IsNormal B (additiveSeries B f) :=
  isNormal_of_tendsto_dyadicEntropy hB (additiveSeries B f)
    (tendsto_dyadicEntropy_of_companion hf hM0 hM hB hstar)

end LambertDigits.Averages

import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.CorrectionSeries
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Addition

/-! # Entropy transfer from the completely additive companion

Proposition compares the actual orbit word entropies of `f` and `f*`.
The exact Lambert difference is supplied by `CorrectionSeries`; the reconstruction
uses the sharper one-bit carry bound proved in `Entropy.Addition`.
-/

namespace LambertDigits.Averages

/-- Dyadic orbit-word entropy is subadditive under addition, up to one carry bit.
-/
theorem blockEntropy_dyadic_add_le {B : ℕ} (hB : 0 < B) (R : ℕ)
    (α β N : ℝ) (hN : 1 ≤ N) :
    blockEntropy B R (dyadicFreq B R (α + β) N) ≤
      blockEntropy B R (dyadicFreq B R α N) +
        blockEntropy B R (dyadicFreq B R β N) + 1 := by
  rw [blockEntropy_dyadicFreq_eq hB R (α + β) N hN,
    blockEntropy_dyadicFreq_eq hB R α N hN,
    blockEntropy_dyadicFreq_eq hB R β N hN]
  simpa only [mul_add] using (dyadicSample N hN).H_wordCode_add_le hB R
    (fun m => (B : ℝ) ^ m * α) (fun m => (B : ℝ) ^ m * β)

/-- The faithful entropy comparison used in Proposition. The loss is one bit,
which is sharper than the paper's `log₂ 3`; the final theorem is unchanged.
-/
theorem companion_entropy_transfer {B : ℕ} (hB : 0 < B) (f : ℕ → ℤ)
    (R : ℕ) (N : ℝ) (hN : 1 ≤ N) :
    blockEntropy B R (dyadicFreq B R (additiveSeries B f) N) ≥
      blockEntropy B R (dyadicFreq B R (additiveSeries B (additiveCompanion f)) N) -
        blockEntropy B R (dyadicFreq B R
          (additiveSeries B (additiveCompanion f) - additiveSeries B f) N) - 1 := by
  have h := blockEntropy_dyadic_add_le hB R (additiveSeries B f)
    (additiveSeries B (additiveCompanion f) - additiveSeries B f) N hN
  rw [add_sub_cancel] at h
  linarith

end LambertDigits.Averages

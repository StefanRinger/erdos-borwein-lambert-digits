import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Scale-local maximal entropy

This is the common conclusion of Theorem and Proposition and the input to
the logarithmic-normality argument. The finite scale weights may depend on the
block length and the tolerance, but are fixed before the sample size tends to
infinity. Entropies are in bits and are not divided by their maximal value.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- **Scale-local maximal block entropy** (Theorem and Proposition).
For each positive block length and tolerance, a fixed convex combination of finitely
many dilated dyadic empirical laws eventually has average entropy at least
`(1-ε)r log₂ B`. Using entropy in bits avoids a zero normalizing denominator;
for `B≥2` and `r≥1` this is exactly the paper's normalized formulation.
-/
def HasScaleLocalMaxEntropy (B : ℕ) (α : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ D : ℕ, 1 ≤ D ∧ ∃ w : Fin D → ℝ,
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
        ∀ᶠ N : ℝ in atTop,
          (1 - ε) * (r * Real.logb 2 B) ≤
            ∑ d : Fin D, w d * blockEntropy B r
              (dyadicFreq B r α (N / (d.val + 1 : ℕ)))

end LambertDigits.Averages

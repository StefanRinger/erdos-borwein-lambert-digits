import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel

/-!
# Entropy inequality for arbitrary sequences

The argument uses the finite block entropy inequality.
The sample is arbitrarily weighted, and the sequence need be neither
stationary nor independent. Entropies here are in bits. The boundary
costs are even smaller than in the commonly used variant with factor two.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Foundations.Entropy

/-- Subadditivity over all block offsets, with an explicit boundary term.
This is the finite core of the short-word passage in Proposition.
-/
theorem entropy_sequences_inequality {ι : Type*} (S : LambertDigits.Averages.Sample ι)
    {B ell r : ℕ} (hB : 0 < B) (hr : 0 < r) (z : ι → ℕ → Fin B) :
    (r : ℝ) * S.H (fun i => LambertDigits.Averages.wordAt (z i) 0 ell) ≤
      ∑ m ∈ Finset.range ell,
        S.H (fun i => LambertDigits.Averages.wordAt (z i) m r) +
          (r : ℝ) ^ 2 * Real.logb 2 B :=
  S.mul_wordEntropy_le_sum hB hr z

/-- The averaged shifted word distribution has the required short-word
entropy; the boundary costs are `r² log₂ B / ell`. -/
theorem entropy_sequences_uniform_shift {ι : Type*}
    (S : LambertDigits.Averages.Sample ι) {B ell r : ℕ}
    (hB : 0 < B) (hr : 0 < r) (hrl : r ≤ ell) (z : ι → ℕ → Fin B) :
    (r : ℝ) / ell * S.H (fun i => LambertDigits.Averages.wordAt (z i) 0 ell) -
      (r : ℝ) ^ 2 * Real.logb 2 B / ell ≤
      (S.uniformExtension ell (hr.trans_le hrl)).H
        (fun p => LambertDigits.Averages.wordAt (z p.1) p.2 r) :=
  S.wordEntropy_ge_uniformShift hB hr hrl z

#print axioms entropy_sequences_inequality
#print axioms entropy_sequences_uniform_shift

end LambertDigits.Foundations.Entropy

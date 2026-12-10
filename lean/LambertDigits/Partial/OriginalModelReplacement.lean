import LambertDigits.Partial.OriginalLabelWeights
import LambertDigits.Partial.RationalNaturalWeights

/-!
# Replacing the recorded original model after summing its kernel weights

Both recorded tests accept the actual original unit class and require
equality of the joint phase. A discarded label is never accepted merely
because both sources have the same discarded value. The arithmetic
source is the exact real dyadic sample, normalized by that real scale.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the periodic
record of one original mark class together with the common phase. -/
def originalLabelWeight (r R γ P k b n : ℕ) : ℂ :=
  labelPairIndicator (d.periodicMarkLabel r P k)
    (acceptedOriginalLabels c t r R γ) b n

/-- Paper: prop:res-collision-upper (Proposition 3.4), the empirical
recorded pair weight on the literal real source. -/
def originalLabelSourceMean (r R γ P k : ℕ) (u : ℝ) (b : ℕ) : ℂ :=
  sourcesMean u (originalLabelWeight d r R γ P k b)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the recorded
model sum with its common Poisson mean and literal slope r/t. -/
def originalLabelModelSum (r R γ P k : ℕ) (μ L u : ℝ) (S : Finset ℕ) : ℂ :=
  ∑ b ∈ S, originalLabelSourceMean d r R γ P k u b *
    poissonDifferenceMean μ
      (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))

/-- Paper: prop:res-collision-upper (Proposition 3.4), the original
recorded class/phase weight is bounded independently of every cutoff. -/
theorem originalLabelWeightNormLe (r R γ P k b n : ℕ) :
    ‖originalLabelWeight d r R γ P k b n‖ ≤ 1 :=
  labelPairIndicatorNormLe _ _ b n

/-- Paper: prop:res-collision-upper (Proposition 3.4), the recorded
original weight has exactly the available source period. -/
theorem originalLabelWeightPeriodic (r R γ P k b : ℕ) :
    Function.Periodic (originalLabelWeight d r R γ P k b) (d.markPeriod r P k) :=
  labelPairIndicatorPeriodic (d.periodicMarkLabel_periodic r P k) _ b

/-- Paper: prop:res-collision-upper (Proposition 3.4), a dynamic and
a fixed record are compared through the same actual original labels.
The error is uniform in every source gap bounded by the real source scale. -/
theorem originalLabelMeansMismatchLe (r R γ P k P' k' b : ℕ) {u : ℝ}
    (hu : 0 < u) (hb : (b : ℝ) ≤ u)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (hS' : ∀ p ∈ d.factors.S₀, p ≤ P') :
    ‖originalLabelSourceMean d r R γ P k u b -
      originalLabelSourceMean d r R γ P' k' u b‖ ≤
        6 * (LambertDigits.Binary.badTypeError P k + LambertDigits.Binary.badTypeError P' k') := by
  let actual : ℂ := sourcesMean u
    (labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b)
  have hfirst : ‖actual - originalLabelSourceMean d r R γ P k u b‖ ≤
      6 * LambertDigits.Binary.badTypeError P k := by
    change ‖sourcesMean u (fun n =>
      labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n) -
      sourcesMean u (fun n =>
        labelPairIndicator (d.periodicMarkLabel r P k) (acceptedOriginalLabels c t r R γ) b n)‖ ≤ _
    simpa only [mul_one] using
      originalLabelPairMismatchLe d r R γ P k b hu hb (by norm_num : (0 : ℝ) ≤ 1)
        hS (fun _ => 1) (fun _ => by norm_num)
  have hsecond : ‖actual - originalLabelSourceMean d r R γ P' k' u b‖ ≤
      6 * LambertDigits.Binary.badTypeError P' k' := by
    change ‖sourcesMean u (fun n =>
      labelPairIndicator (d.literalMarkLabel r) (acceptedOriginalLabels c t r R γ) b n) -
      sourcesMean u (fun n =>
        labelPairIndicator (d.periodicMarkLabel r P' k') (acceptedOriginalLabels c t r R γ) b n)‖ ≤ _
    simpa only [mul_one] using
      originalLabelPairMismatchLe d r R γ P' k' b hu hb (by norm_num : (0 : ℝ) ≤ 1)
        hS' (fun _ => 1) (fun _ => by norm_num)
  calc
    _ ≤ ‖originalLabelSourceMean d r R γ P k u b - actual‖ +
        ‖actual - originalLabelSourceMean d r R γ P' k' u b‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ actual _
    _ = ‖actual - originalLabelSourceMean d r R γ P k u b‖ +
        ‖actual - originalLabelSourceMean d r R γ P' k' u b‖ := by rw [norm_sub_rev]
    _ ≤ 6 * LambertDigits.Binary.badTypeError P k + 6 * LambertDigits.Binary.badTypeError P' k' :=
      add_le_add hfirst hsecond
    _ = _ := by ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), common proof of
thm:res-partial (Theorem 3.19(ii)). The original mark/phase replacement
is paid after the absolute kernel weights are summed. The absolute
constant precedes every dataset and every cutoff; there is no gap-count factor.
-/
theorem originalModelReplacementBound :
    ∃ C : ℝ, 0 < C ∧ ∀ c t : ℕ, ∀ d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t,
      ∀ r R γ P k P' k' : ℕ, 0 < r →
      (∀ p ∈ d.factors.S₀, p ≤ P) → (∀ p ∈ d.factors.S₀, p ≤ P') →
      ∀ μ L u : ℝ, 0 ≤ μ → 1 ≤ L → 0 < u → ∀ S : Finset ℕ,
      (∀ b ∈ S, (b : ℝ) ≤ u) →
        ‖originalLabelModelSum d r R γ P k μ L u S -
          originalLabelModelSum d r R γ P' k' μ L u S‖ ≤
            (6 * (LambertDigits.Binary.badTypeError P k + LambertDigits.Binary.badTypeError P' k')) *
              ((t : ℝ) * C) := by
  obtain ⟨C, hC, hbound⟩ := rationalNaturalWeightedError
  refine ⟨C, hC, ?_⟩
  intro c t d r R γ P k P' k' hr hS hS' μ L u hμ hL hu S hgap
  exact hbound r t hr d.one_le_t μ hμ L hL S
    (originalLabelSourceMean d r R γ P k u)
    (originalLabelSourceMean d r R γ P' k' u)
    (6 * (LambertDigits.Binary.badTypeError P k + LambertDigits.Binary.badTypeError P' k'))
    (mul_nonneg (by norm_num) (add_nonneg (LambertDigits.Binary.badTypeError_nonneg _ _)
      (LambertDigits.Binary.badTypeError_nonneg _ _)))
    (fun b hb => originalLabelMeansMismatchLe d r R γ P k P' k' b hu (hgap b hb) hS hS')

end LambertDigits.Partial

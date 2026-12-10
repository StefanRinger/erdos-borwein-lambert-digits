import LambertDigits.Correlation.Scale.Contract
import LambertDigits.Foundations.Canonical.Collision.ScalesBasis

noncomputable section
open Filter MeasureTheory LambertDigits.Collision
open scoped Topology

namespace LambertDigits.Correlation.Scale

theorem collision_from_small_absolute_means
    (hmMinus : Measurable minusDeviation)
    (hmTau : ∀ R : ℕ, 1 ≤ R → Measurable (tauDeviation R))
    (hMinus : LambertDigits.Probability.logScalesPaperSmall (fun _ Y => |minusDeviation Y|))
    (hTau : ∀ R : ℕ, 1 ≤ R → LambertDigits.Probability.logScalesPaperSmall (fun _ Y => |tauDeviation R Y|)) :
    collisionFromLog := by
  let G : ℕ → ℝ → ℝ := fun R Y => if 1 ≤ R then |tauDeviation R Y| else |minusDeviation Y|
  have hGm (R : ℕ) : Measurable (G R) := by
    by_cases hR : 1 ≤ R
    · simpa only [G, if_pos hR, Real.norm_eq_abs] using (hmTau R hR).norm
    · simpa only [G, if_neg hR, Real.norm_eq_abs] using hmMinus.norm
  have hG0 (R : ℕ) (Y : ℝ) : 0 ≤ G R Y := by
    unfold G
    split_ifs <;> positivity
  have hsmall : LambertDigits.Probability.logScalesPaperSmall G := by
    intro R
    by_cases hR : 1 ≤ R
    · simpa only [G, if_pos hR] using hTau R hR R
    · simpa only [G, if_neg hR] using hMinus R
  obtain ⟨scales, hscales, hlim⟩ := common_logFull_scales hGm hG0 hsmall
  refine ⟨scales, hscales, ?_, fun R hR => ?_⟩
  · apply squeeze_zero (fun _ => le_max_left _ _) (fun _ => max_le (abs_nonneg _) (le_abs_self _))
    simpa only [G, if_neg (by decide : ¬ (1 : ℕ) ≤ 0)] using hlim 0
  · apply squeeze_zero (fun _ => le_max_left _ _) (fun _ => max_le (abs_nonneg _) (le_abs_self _))
    simpa only [G, if_pos hR] using hlim R

#check @collision_from_small_absolute_means
#print axioms collision_from_small_absolute_means
end LambertDigits.Correlation.Scale

import LambertDigits.Partial.ActiveHeights
import LambertDigits.Partial.ActiveSlopeExcess
import LambertDigits.Partial.ActiveResiduePairTotals

/-! General pointwise residue-class identities.
No logarithmic scale-selection conclusion is asserted here. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Collision
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem active_physicalCollision_eq (r L : ℕ) (ξ : Fin L) (u : ℝ) :
    d.activeOmegaData.physicalCollision r (fun n => n % L = ξ.val) u =
      d.activeSlopeMean r L ξ u := by
  unfold physicalCollision PairTransfer.intervalPairs PairTransfer.orderedPairs
    activeSlopeMean activeSlopePairs LambertDigits.Arithmetic.Model.sample
  simp_rw [d.active_physicalHeight_eq]

theorem sum_active_slope_mean_le {r L : ℕ} (hr : 0 < r) (hL : 0 < L)
    (u : ℝ) :
    (∑ ξ : Fin L, d.activeSlopeMean r L ξ u) ≤
      (t : ℝ) / (2 * r * L) + ∑ ξ : Fin L, d.activeSlopeExcess r L ξ u := by
  have hh : (∑ ξ : Fin L, d.activeSlopeMean r L ξ u) ≤
      ∑ ξ : Fin L, ((t : ℝ) / (2 * r) * (1 / (L : ℝ)) ^ 2 +
        d.activeSlopeExcess r L ξ u) := by
    apply sum_le_sum
    intro ξ _
    have hm := le_max_right 0
      (d.activeSlopeMean r L ξ u - (t : ℝ) / (2 * r) * (1 / (L : ℝ)) ^ 2)
    change _ ≤ d.activeSlopeExcess r L ξ u at hm
    linarith
  apply hh.trans_eq
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  congr 1
  field_simp

/-- All classes and all source dilations are summed before the good scales are chosen. -/
theorem active_residue_classes_collision_mean_le {r L : ℕ} (hr : 0 < r) (hL : 0 < L)
    (Y : ℝ) :
    d.activeOmegaData.residueClassesCollisionMean r L (1 / 2) Y ≤
      (t : ℝ) / (2 * r * L) +
        dilationMean (fun u => ∑ ξ : Fin L, d.activeSlopeExcess r L ξ u) Y := by
  have hM : (M Y (1 / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).ne'
  unfold residueClassesCollisionMean
  simp_rw [d.active_physicalCollision_eq]
  apply (div_le_div_of_nonneg_right
    (sum_le_sum (s := words Y (1 / 2)) (fun (a : ℕ) _ =>
      d.sum_active_slope_mean_le hr hL (N Y / (a : ℝ))))
    (Nat.cast_nonneg (M Y (1 / 2)))).trans_eq
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div]
  have he : ((words Y (1 / 2)).card : ℝ) * ((t : ℝ) / (2 * r * L)) /
      M Y (1 / 2) = (t : ℝ) / (2 * r * L) := by
    change (M Y (1 / 2) : ℝ) * _ / M Y (1 / 2) = _
    field_simp
  rw [he]
  congr 1
  simp only [M, N, words_half_eq_full, dilationMean]

theorem active_residue_classes_excess_le {r L : ℕ} (hr : 0 < r) (hL : 0 < L)
    (Y : ℝ) :
    max 0 (d.activeOmegaData.residueClassesCollisionMean r L (1 / 2) Y -
      (t : ℝ) / (2 * r * L)) ≤
      dilationMean (fun u => ∑ ξ : Fin L, d.activeSlopeExcess r L ξ u) Y := by
  apply max_le
  · exact dilation_mean_nonneg
      (fun u => sum_nonneg (fun ξ _ => d.active_slope_excess_nonneg r L ξ u)) Y
  · linarith [d.active_residue_classes_collision_mean_le hr hL Y]

end LambertDigits.NumberFields.Galois.PartiallyActiveData

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual joint
residue-field collision mean has vanishing positive excess along all real scales.
-/
theorem activeResidueCollisionExcessOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    Tendsto (fun Y => max 0
      (d.activeOmegaData.residueClassesCollisionMean r L (1 / 2) Y -
        (t : ℝ) / (2 * r * L))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => le_max_left _ _)
    (d.active_residue_classes_excess_le hr hL)
    (activeSlopeDilationOfHighInput d hhigh hr hL htL hrL)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf source
closes the actual residue-field collision mean on every real scale.
-/
theorem activeResidueCollisionExcessTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    Tendsto (fun Y => max 0
      (d.activeOmegaData.residueClassesCollisionMean r L (1 / 2) Y -
        (t : ℝ) / (2 * r * L))) atTop (𝓝 0) :=
  activeResidueCollisionExcessOfHighInput d
    (partialUniformHighFrequencyInput d hAS hhalf) hr hL htL hrL

end LambertDigits.Partial

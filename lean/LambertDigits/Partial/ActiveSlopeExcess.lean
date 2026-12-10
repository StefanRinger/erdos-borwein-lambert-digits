import LambertDigits.Partial.ActiveSlopePairs
import LambertDigits.Correlation.Natural.Dilation

/-! Pointwise slope excess for the low-frequency scaling comparison.
No logarithmic integration or scale-selection conclusion is asserted here. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Collision LambertDigits.Binary.ProxyScaleTransfer
variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeSlopeExcess (r L : ℕ) (ξ : Fin L) (u : ℝ) : ℝ :=
  max 0 (d.activeSlopeMean r L ξ u - (t : ℝ) / (2 * r) * (1 / (L : ℝ)) ^ 2)

theorem active_slope_excess_nonneg (r L : ℕ) (ξ : Fin L) (u : ℝ) :
    0 ≤ d.activeSlopeExcess r L ξ u := le_max_left _ _

theorem active_slope_excess_le {r L : ℕ} (hr : 0 < r) (hL : 0 < L)
    (hrL : r ∣ L) (ξ : Fin L) {u : ℝ} (hu : 0 < u) :
    d.activeSlopeExcess r L ξ u ≤ (r : ℝ) *
      d.activeResidueClassesExcess (r * L) (scaledResidueClass hr ξ) ((r : ℝ) * u) := by
  have hh := d.active_slope_mean_le hr hrL ξ hu
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hv : (t : ℝ) / (2 * r) * (1 / (L : ℝ)) ^ 2 =
      (r : ℝ) * ((t : ℝ) * (1 / ((r * L : ℕ) : ℝ)) ^ 2 / 2) := by
    push_cast
    field_simp [hr0, hL0]
  rw [activeSlopeExcess, hv]
  apply max_le (mul_nonneg (Nat.cast_nonneg _) (d.active_classes_excess_nonneg _ _ _))
  have hm := mul_le_mul_of_nonneg_left (le_max_right 0
    (d.activeClassesCollisionMean
      (fun n => n % (r * L) = (scaledResidueClass hr ξ).val) ((r : ℝ) * u) -
        (t : ℝ) * (1 / ((r * L : ℕ) : ℝ)) ^ 2 / 2)) (Nat.cast_nonneg r)
  change _ ≤ (r : ℝ) * d.activeResidueClassesExcess _ _ _ at hm
  calc
    _ ≤ (r : ℝ) * d.activeClassesCollisionMean
        (fun n => n % (r * L) = (scaledResidueClass hr ξ).val) ((r : ℝ) * u) -
        (r : ℝ) * ((t : ℝ) * (1 / ((r * L : ℕ) : ℝ)) ^ 2 / 2) := sub_le_sub_right hh _
    _ = (r : ℝ) * (d.activeClassesCollisionMean
        (fun n => n % (r * L) = (scaledResidueClass hr ξ).val) ((r : ℝ) * u) -
        (t : ℝ) * (1 / ((r * L : ℕ) : ℝ)) ^ 2 / 2) := by ring
    _ ≤ _ := hm

end LambertDigits.NumberFields.Galois.PartiallyActiveData

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), genuine active collision
excess for arbitrary positive resonance slope and fixed source residue.
-/
theorem activeSlopeExcessOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L)
    (ξ : Fin L) :
    Tendsto (d.activeSlopeExcess r L ξ) atTop (𝓝 0) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hscale : Tendsto (fun u : ℝ => (r : ℝ) * u) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hrr).mpr tendsto_id
  have hbase := activeResidueExcessOfHighInput d hhigh (Nat.mul_pos hr hL)
    (htL.trans (dvd_mul_left L r)) (LambertDigits.NumberFields.Galois.PartiallyActiveData.scaledResidueClass hr ξ)
  have hlim : Tendsto (fun u : ℝ => (r : ℝ) *
      d.activeResidueClassesExcess (r * L)
        (LambertDigits.NumberFields.Galois.PartiallyActiveData.scaledResidueClass hr ξ) ((r : ℝ) * u))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hbase.comp hscale).const_mul (r : ℝ)
  apply squeeze_zero' (Eventually.of_forall (d.active_slope_excess_nonneg r L ξ)) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact d.active_slope_excess_le hr hL hrL ξ hu

/-- Paper: thm:res-partial (Theorem 3.19(ii)), all fixed source residues
are summed before passing to the actual dilation average.
-/
theorem activeSlopeDilationOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    Tendsto (LambertDigits.Collision.dilationMean
      (fun u => ∑ ξ : Fin L, d.activeSlopeExcess r L ξ u)) atTop (𝓝 0) := by
  apply LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (Fin L))
      (fun ξ _ => activeSlopeExcessOfHighInput d hhigh hr hL htL hrL ξ)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf source
closes the actual arbitrary-slope residue excess.
-/
theorem activeSlopeExcessTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L)
    (ξ : Fin L) :
    Tendsto (d.activeSlopeExcess r L ξ) atTop (𝓝 0) :=
  activeSlopeExcessOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    hr hL htL hrL ξ

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the nonhalf source
closes the true finite dilation average of all residue excesses.
-/
theorem activeSlopeExcessDilationTendsto
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    Tendsto (LambertDigits.Collision.dilationMean
      (fun u => ∑ ξ : Fin L, d.activeSlopeExcess r L ξ u)) atTop (𝓝 0) :=
  activeSlopeDilationOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    hr hL htL hrL

end LambertDigits.Partial

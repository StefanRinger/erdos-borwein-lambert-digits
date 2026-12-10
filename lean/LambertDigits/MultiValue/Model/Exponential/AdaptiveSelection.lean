import LambertDigits.MultiValue.Model.Exponential.AdaptiveGain
import LambertDigits.MultiValue.Model.Exponential.AdaptiveVariance
import LambertDigits.MultiValue.Model.Exponential.MembershipScales
import LambertDigits.MultiValue.Model.Exponential.ConcreteMeanIdentity
import LambertDigits.MultiValue.Model.Exponential.LocalAtoms
import LambertDigits.MultiValue.Model.Exponential.FullCardMass

/-! # The literal adaptive parameters in the concrete full-card selection

Every field below is a
defined arithmetic quantity. In particular the centers are the actual
outside-count centers, and the gap is the specified real gap.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

include p in
theorem L0_pos (Y : ℕ) : 0 < L0 d Y := by
  have hmass : 1 < lambda d Y := by
    have h := d.activeMass_ge_two (Y : ℝ)
    change 1 < d.activeMass (Y : ℝ)
    linarith
  have hnu : 0 < nu d Y := log_pos hmass
  exact Nat.ceil_pos.mpr (rpow_pos_of_pos hnu _)

theorem atomK_pos (κ : ℝ) (Y : ℕ) : 0 < p.atomK κ Y := by
  have hL : (0 : ℝ) < L0 d Y := Nat.cast_pos.mpr (p.L0_pos Y)
  have ht := (p.totalWeight_bounds Y).1
  have hc : (0 : ℝ) ≤ ⌈p.gapArgument κ Y⌉₊ := Nat.cast_nonneg _
  unfold atomK
  nlinarith

def angle (B Y : ℕ) : ℝ := log (B : ℝ) / log (p.base Y)
def angleMin (_p : WindowPivot d) (B : ℕ) : ℝ := log (B : ℝ) / log d.K
def angleMax (_p : WindowPivot d) (B : ℕ) : ℝ := log (B : ℝ) / log 2
def reserveConstant (B : ℕ) : ℝ :=
  fullCardLocalConstant p.varianceConstant / (16 * p.angleMax B)

theorem angle_pos {B : ℕ} (hB : 2 ≤ B) (Y : ℕ) : 0 < p.angle B Y :=
  div_pos (log_pos (by exact_mod_cast (show 1 < B by omega))) (p.log_base_pos Y)

theorem angleMin_pos {B : ℕ} (hB : 2 ≤ B) : 0 < p.angleMin B :=
  div_pos (log_pos (by exact_mod_cast (show 1 < B by omega)))
    (log_pos (by linarith [d.two_le_K]))

theorem angleMax_pos {B : ℕ} (hB : 2 ≤ B) : 0 < p.angleMax B :=
  div_pos (log_pos (by exact_mod_cast (show 1 < B by omega))) (log_pos (by norm_num))

theorem angle_bounds {B : ℕ} (hB : 2 ≤ B) (Y : ℕ) :
    p.angleMin B ≤ p.angle B Y ∧ p.angle B Y ≤ p.angleMax B := by
  have hB' : 0 ≤ log (B : ℝ) :=
    (log_pos (by exact_mod_cast (show 1 < B by omega))).le
  exact ⟨div_le_div_of_nonneg_left hB' (p.log_base_pos Y) (p.log_base_bounds Y).2,
    div_le_div_of_nonneg_left hB' (log_pos (by norm_num)) (p.log_base_bounds Y).1⟩

theorem reserveConstant_pos {B : ℕ} (hB : 2 ≤ B) : 0 < p.reserveConstant B :=
  div_pos (fullCardLocalConstant_pos _) (mul_pos (by norm_num) (p.angleMax_pos hB))

/-- actual adaptive selection parameters.
-/
def selection (B : ℕ) (κ : ℝ) (Y : ℕ) : SelectionParameters rank where
  pivot := p.classIndex Y
  angle := p.angle B Y
  theta := p.classWeight Y
  center := MembershipParameters.center d Y
  H := p.cellH Y
  L0 := L0 d Y
  gap := p.atomK κ Y
  gap_pos := p.atomK_pos κ Y
  threshold := p.reserveConstant B * varrho d Y * p.cellH Y

theorem selection_threshold_pos_eventually {B : ℕ} (hB : 2 ≤ B) (κ : ℝ) :
    ∀ᶠ Y in atTop, 0 < (p.selection B κ Y).threshold := by
  filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0] with Y hH
  exact mul_pos (mul_pos (p.reserveConstant_pos hB)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y))
    (Nat.cast_pos.mpr hH)

theorem selection_class_logs (B : ℕ) (κ : ℝ) (Y : ℕ) (b : Fin rank) :
    log (a (p.selection B κ Y).pivot : ℝ) * (p.selection B κ Y).theta b =
      log (a b : ℝ) := by
  change log (p.base Y) * (log (a b : ℝ) / log (p.base Y)) = _
  field_simp [(p.log_base_pos Y).ne']

theorem selection_base_log (B : ℕ) (κ : ℝ) (Y : ℕ) :
    log (a (p.selection B κ Y).pivot : ℝ) * (p.selection B κ Y).angle =
      log (B : ℝ) := by
  change log (p.base Y) * (log (B : ℝ) / log (p.base Y)) = _
  field_simp [(p.log_base_pos Y).ne']

theorem selection_totalMean_eq (B : ℕ) (κ : ℝ) (Y : ℕ) :
    (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)) =
      ∑ b : Fin rank, p.classWeight Y b *
        (d.classWindowMass (Y : ℝ) b + (MembershipParameters.center d Y b : ℝ)) :=
  (p.selection B κ Y).toCellParameters.totalMean_eq_sum (p.classWeight_self Y) _

theorem selection_totalMean_ge_mean (B : ℕ) (κ : ℝ) (Y : ℕ) :
    p.mean Y ≤ (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)) := by
  rw [p.selection_totalMean_eq]
  have hcenter (b : Fin rank) : (0 : ℝ) ≤ MembershipParameters.center d Y b :=
    by exact_mod_cast MembershipParameters.center_nonneg d Y b
  have hs := Finset.single_le_sum (s := (univ : Finset (Fin rank)))
    (fun b _ => mul_nonneg (p.classWeight_pos Y b).le
      (add_nonneg (d.classWindowMass_nonneg (Y : ℝ) b) (hcenter b)))
    (mem_univ (p.classIndex Y))
  rw [p.classWeight_self, one_mul] at hs
  change d.classWindowMass (Y : ℝ) (p.classIndex Y) ≤ _
  exact (le_add_of_nonneg_right (hcenter _)).trans hs

theorem selection_totalMean_nonneg (B : ℕ) (κ : ℝ) (Y : ℕ) :
    0 ≤ (p.selection B κ Y).totalMean (d.classWindowMass (Y : ℝ)) :=
  (p.mean_nonneg Y).trans (p.selection_totalMean_ge_mean B κ Y)

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

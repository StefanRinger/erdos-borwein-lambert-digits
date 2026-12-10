import LambertDigits.MultiValue.Model.Exponential.AdaptiveSelection
import LambertDigits.MultiValue.Model.Exponential.AdaptiveMeanScales

/-! # The real-base adaptive selection for the full Pisot source

the forward model retains the integer paper geometry
at B=2, while these cell angles and entropy gains use the true real β.
The pivot is selected from all active values, without independence.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

def realAngle (β : ℝ) (Y : ℕ) : ℝ := log β / log (p.base Y)
def realAngleMin (_p : WindowPivot d) (β : ℝ) : ℝ := log β / log d.K
def realAngleMax (_p : WindowPivot d) (β : ℝ) : ℝ := log β / log 2
def realReserveConstant (β : ℝ) : ℝ :=
  fullCardLocalConstant p.varianceConstant / (16 * p.realAngleMax β)

theorem realAngle_pos {β : ℝ} (hβ : 1 < β) (Y : ℕ) : 0 < p.realAngle β Y :=
  div_pos (log_pos hβ) (p.log_base_pos Y)

theorem realAngleMin_pos {β : ℝ} (hβ : 1 < β) : 0 < p.realAngleMin β :=
  div_pos (log_pos hβ)
    (log_pos (by linarith [d.two_le_K]))

theorem realAngleMax_pos {β : ℝ} (hβ : 1 < β) : 0 < p.realAngleMax β :=
  div_pos (log_pos hβ) (log_pos (by norm_num))

theorem realAngle_bounds {β : ℝ} (hβ : 1 < β) (Y : ℕ) :
    p.realAngleMin β ≤ p.realAngle β Y ∧ p.realAngle β Y ≤ p.realAngleMax β := by
  have hβ' : 0 ≤ log β :=
    (log_pos hβ).le
  exact ⟨div_le_div_of_nonneg_left hβ' (p.log_base_pos Y) (p.log_base_bounds Y).2,
    div_le_div_of_nonneg_left hβ' (log_pos (by norm_num)) (p.log_base_bounds Y).1⟩

theorem realReserveConstant_pos {β : ℝ} (hβ : 1 < β) : 0 < p.realReserveConstant β :=
  div_pos (fullCardLocalConstant_pos _) (mul_pos (by norm_num) (p.realAngleMax_pos hβ))

/-- actual adaptive parameters for the real reading base.
-/
def realSelection (β : ℝ) (κ : ℝ) (Y : ℕ) : SelectionParameters rank where
  pivot := p.classIndex Y
  angle := p.realAngle β Y
  theta := p.classWeight Y
  center := MembershipParameters.center d Y
  H := p.cellH Y
  L0 := L0 d Y
  gap := p.atomK κ Y
  gap_pos := p.atomK_pos κ Y
  threshold := p.realReserveConstant β * varrho d Y * p.cellH Y

theorem realSelection_threshold_pos_eventually {β : ℝ} (hβ : 1 < β) (κ : ℝ) :
    ∀ᶠ Y in atTop, 0 < (p.realSelection β κ Y).threshold := by
  filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0] with Y hH
  exact mul_pos (mul_pos (p.realReserveConstant_pos hβ)
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y))
    (Nat.cast_pos.mpr hH)

theorem realSelection_class_logs (β : ℝ) (κ : ℝ) (Y : ℕ) (b : Fin rank) :
    log (a (p.realSelection β κ Y).pivot : ℝ) * (p.realSelection β κ Y).theta b =
      log (a b : ℝ) := by
  change log (p.base Y) * (log (a b : ℝ) / log (p.base Y)) = _
  field_simp [(p.log_base_pos Y).ne']

theorem realSelection_base_log (β : ℝ) (κ : ℝ) (Y : ℕ) :
    log (a (p.realSelection β κ Y).pivot : ℝ) * (p.realSelection β κ Y).angle =
      log β := by
  change log (p.base Y) * (log β / log (p.base Y)) = _
  field_simp [(p.log_base_pos Y).ne']

/-- the full weighted mean is unchanged by the reading base.
-/
theorem realSelection_totalMean_eq (β κ : ℝ) (Y : ℕ) (mean : Fin rank → ℝ) :
    (p.realSelection β κ Y).totalMean mean = (p.selection 2 κ Y).totalMean mean := rfl

theorem realSelection_totalMean_ge_mean (β κ : ℝ) (Y : ℕ) :
    p.mean Y ≤ (p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)) :=
  p.selection_totalMean_ge_mean 2 κ Y

theorem realSelection_totalMean_nonneg (β κ : ℝ) (Y : ℕ) :
    0 ≤ (p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)) :=
  p.selection_totalMean_nonneg 2 κ Y

theorem realSelection_totalMean_div_wordLength_tendsto_zero (β κ : ℝ) :
    Tendsto (fun Y => (p.realSelection β κ Y).totalMean (d.classWindowMass (Y : ℝ)) /
      (d.wordLengthNat Y : ℝ)) atTop (𝓝 0) :=
  p.selection_totalMean_div_wordLength_tendsto_zero 2 κ

#print axioms realSelection_base_log
#print axioms realSelection_totalMean_div_wordLength_tendsto_zero
end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

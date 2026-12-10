import LambertDigits.MultiValue.Model.Exponential.AdaptiveWidth
import LambertDigits.MultiValue.Model.Exponential.AdaptiveWindows
import LambertDigits.MultiValue.Model.Exponential.AtomScaleBounds

/-! # The literal gap and width inequalities of the actual adaptive atoms -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

theorem selection_rhoMin (B : ℕ) (κ : ℝ) (Y : ℕ) :
    (p.selection B κ Y).rhoMin a = p.rhoMin Y := by
  simp only [CellParameters.rhoMin, selection, rhoMin, totalWeight, base, neg_mul]

theorem selection_rhoMax (B : ℕ) (κ : ℝ) (Y : ℕ) :
    (p.selection B κ Y).rhoMax a = p.rhoMax Y := rfl

theorem selection_tailFactor (B : ℕ) (κ : ℝ) (Y : ℕ) :
    (p.selection B κ Y).tailFactor (a (p.selection B κ Y).pivot)
      (d.truncationLengthNat B Y) = p.tailFactor κ B Y := rfl

/-- the literal target word length leaves a strict
positive gap after the actual pivot envelope and both tails are included.
-/
theorem gap_bound_eventually (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop,
      p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ)) * (1 + p.tailFactor κ B Y) <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ d.wordLengthNat Y) / |(d.coeff 1 : ℝ)| := by
  have habs : 0 < |(d.coeff 1 : ℝ)| := abs_pos.mpr (exceptional_constant_ne_zero d)
  have hCT : 0 < (1 : ℝ) / |(d.coeff 1 : ℝ)| := one_div_pos.mpr habs
  have hB' : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hpow : Tendsto (fun Y => (B : ℝ) ^ d.wordLengthNat Y) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hB').comp d.wordLengthNat_tendsto
  have htarget : Tendsto (fun Y => (1 / (B : ℝ) ^ d.wordLengthNat Y) /
      |(d.coeff 1 : ℝ)|) atTop (𝓝 0) := by
    have hi : Tendsto (fun Y => (1 : ℝ) / (B : ℝ) ^ d.wordLengthNat Y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa only [zero_div] using hi.div_const |(d.coeff 1 : ℝ)|
  filter_upwards [(p.full_gap_tendsto_zero κ hB).eventually_lt_const
      (half_pos hCT), htarget.eventually_le_const (half_pos hCT)] with Y hgap htarget
  linarith

/-- the gap field of `ActualAtomScales` holds for
any carrier with the genuine paper parameters.
-/
theorem selection_gap_bound_eventually (C : ModelData d) {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) (κ : ℝ) :
    ∀ᶠ Y in atTop,
      (p.selection B κ Y).rhoMax a * (a (p.selection B κ Y).pivot : ℝ) ^
        (-4 * ((p.selection B κ Y).H : ℝ)) *
        (1 + (p.selection B κ Y).tailFactor (a (p.selection B κ Y).pivot) (C.J Y)) <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| := by
  simpa only [h.J_eq, h.L_eq, CellParameters.rhoMax, SelectionParameters.tailFactor,
    rhoMax, tailFactor, selectedRatio, totalWeight, selection, base]
    using p.gap_bound_eventually κ hB

/-- the width field holds simultaneously for every
actual cell, using its full weighted mean and its true integer window.
-/
theorem selection_width_bound_eventually (C : ModelData d) {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, ∀ c : C.ActualCell Y (p.selection B κ Y),
      (1 / |(d.coeff 1 : ℝ)|) * (a (p.selection B κ Y).pivot : ℝ) ^
        (-2 * (p.selection B κ Y).totalMean (C.mean Y)) +
        (p.selection B κ Y).rhoMax a *
          (p.selection B κ Y).tailFactor (a (p.selection B κ Y).pivot) (C.J Y) ≤
      (p.selection B κ Y).rhoMin a * log (a (p.selection B κ Y).pivot : ℝ) * cellWidth κ
        (cellWindowLength (p.selection B κ Y).angle
          ((p.selection B κ Y).effectiveMean (C.mean Y))
          ((p.selection B κ Y).center (p.selection B κ Y).pivot)
          (p.selection B κ Y).H c.2) := by
  filter_upwards [p.target_tail_le_cellWidth_eventually hκ
      (show 0 ≤ (1 : ℝ) / |(d.coeff 1 : ℝ)| by positivity) (p.windowUpper_pos hB) hB,
    p.cellWindowLength_comparable_eventually hB,
    p.cellWindowLength_large_eventually hB 1] with Y hwidth hcomp hlarge
  intro c
  have hM : p.mean Y ≤ (p.selection B κ Y).totalMean (C.mean Y) := by
    rw [show C.mean Y = d.classWindowMass (Y : ℝ) from funext (C.mean_eq_classWindowMass h Y)]
    exact p.selection_totalMean_ge_mean B κ Y
  have hw := hwidth ((p.selection B κ Y).totalMean (C.mean Y))
    (cellWindowLength (p.angle B Y) ((p.selection B κ Y).effectiveMean (C.mean Y))
      ((p.selection B κ Y).center (p.selection B κ Y).pivot) (p.cellH Y) c.2) hM
    (lt_of_lt_of_le Nat.zero_lt_one (hlarge _ _ _)) (hcomp _ _ _).2
  simpa only [h.J_eq, CellParameters.rhoMin, CellParameters.rhoMax, SelectionParameters.tailFactor,
    rhoMin, rhoMax, tailFactor, selectedRatio, totalWeight, selection, base, neg_mul] using hw

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

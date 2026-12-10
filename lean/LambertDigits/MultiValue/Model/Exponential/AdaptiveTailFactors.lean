import LambertDigits.MultiValue.Model.Exponential.AdaptiveGain
import LambertDigits.Normality.Divergence.Exponential.AtomLimits

/-! # Exact deterministic factors of the adaptive multivalue tail

The definitions give the real spacing and the coefficient envelopes; the active class may vary with Y.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the true lower coefficient envelope.
-/
def rhoMin (Y : ℕ) : ℝ := p.base Y ^ (-(p.totalWeight Y * L0 d Y))
/-- the true upper coefficient envelope.
-/
def rhoMax (Y : ℕ) : ℝ := p.base Y ^ (p.totalWeight Y * L0 d Y + 1)
/-- the exact geometric ratio of later selected cards.
-/
def selectedRatio (κ : ℝ) (Y : ℕ) : ℝ := p.base Y ^ (-p.atomK κ Y)
/-- the selected-card and unopened-reserve tail.
-/
def tailFactor (κ : ℝ) (B Y : ℕ) : ℝ :=
  p.selectedRatio κ Y / (1 - p.selectedRatio κ Y) +
    (d.truncationLengthNat B Y : ℝ) * p.base Y ^ (-(p.cellH Y : ℝ))
/-- the natural scale for a normalized local interval.
-/
def widthScale (κ : ℝ) (Y : ℕ) : ℝ :=
  p.rhoMin Y * log (p.base Y) * p.atomDelta κ Y

theorem base_pos (Y : ℕ) : 0 < p.base Y := by linarith [p.two_le_base Y]
theorem base_one_le (Y : ℕ) : 1 ≤ p.base Y := by linarith [p.two_le_base Y]
theorem rhoMin_pos (Y : ℕ) : 0 < p.rhoMin Y := rpow_pos_of_pos (p.base_pos Y) _
theorem rhoMax_pos (Y : ℕ) : 0 < p.rhoMax Y := rpow_pos_of_pos (p.base_pos Y) _
theorem selectedRatio_pos (κ : ℝ) (Y : ℕ) : 0 < p.selectedRatio κ Y :=
  rpow_pos_of_pos (p.base_pos Y) _
theorem widthScale_pos (κ : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    0 < p.widthScale κ Y :=
  mul_pos (mul_pos (p.rhoMin_pos Y) (p.log_base_pos Y)) (cellWidth_pos hH)

/-- every power of the adaptive base with a
nonpositive exponent is bounded by the same power of two.
-/
theorem base_rpow_le_two {Y : ℕ} {e : ℝ} (he : e ≤ 0) :
    p.base Y ^ e ≤ (2 : ℝ) ^ e :=
  rpow_le_rpow_of_nonpos (by norm_num) (p.two_le_base Y) he

/-- polynomial factors are absorbed by the true
exponential decay uniformly in every possible selected class.
-/
theorem polynomial_base_decay {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun Y => (p.cellH Y : ℝ) ^ s * p.base Y ^ (-c * p.cellH Y))
      atTop (𝓝 0) := by
  have hu := (polynomial_power_decay (by norm_num : (1 : ℝ) < 2) hc s).comp
    p.cellH_cast_tendsto
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (p.base_pos Y).le _)))
    (Eventually.of_forall (fun Y => mul_le_mul_of_nonneg_left
      (p.base_rpow_le_two (show -c * (p.cellH Y : ℝ) ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)))
      (rpow_nonneg (Nat.cast_nonneg _) _))) hu

/-- the complete class-weight correction is
negligible relative to the actual cell height.
-/
theorem weighted_radius_div_cellH_tendsto_zero :
    Tendsto (fun Y => p.totalWeight Y * L0 d Y / p.cellH Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => totalWeightBound d * ((L0 d Y : ℝ) / p.cellH Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using p.L0_div_cellH_tendsto_zero.const_mul (totalWeightBound d)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by
    have ht := (p.totalWeight_bounds Y).1
    positivity)) _ hu
  filter_upwards with Y
  have hh := mul_le_mul_of_nonneg_right (p.totalWeight_bounds Y).2
    (div_nonneg (Nat.cast_nonneg (L0 d Y)) (Nat.cast_nonneg (p.cellH Y)))
  simpa only [mul_div_assoc] using hh

/-- the reserve envelope has at least one half
cell of exponential decay after both coefficient envelopes are included.
-/
theorem twice_weighted_radius_add_one_le_half_cellH_eventually :
    ∀ᶠ Y in atTop,
      2 * p.totalWeight Y * L0 d Y + 1 ≤ (p.cellH Y : ℝ) / 2 := by
  have hi : Tendsto (fun Y => (1 : ℝ) / p.cellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.cellH_cast_tendsto
  have hh : Tendsto (fun Y =>
      (2 * p.totalWeight Y * L0 d Y + 1) / p.cellH Y) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero, mul_assoc] using
      (p.weighted_radius_div_cellH_tendsto_zero.const_mul 2).add hi
  filter_upwards [hh.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hY hH
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have h := (div_le_iff₀ hHr).mp hY
  linarith

/-- rounding the logarithmic gap preserves
the exact delta factor before the full weight correction.
-/
theorem selectedRatio_le_delta (κ : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    p.selectedRatio κ Y ≤ p.atomDelta κ Y *
      p.base Y ^ (-(2 * p.totalWeight Y + 3) * L0 d Y) := by
  have hδ : 0 < p.atomDelta κ Y := cellWidth_pos hH
  have hceil : -log (p.atomDelta κ Y) ≤
      (⌈p.gapArgument κ Y⌉₊ : ℝ) * log (p.base Y) := by
    calc
      _ = log (1 / p.atomDelta κ Y) := by rw [one_div, log_inv]
      _ ≤ _ := (div_le_iff₀ (p.log_base_pos Y)).mp (Nat.le_ceil _)
  have hn : p.base Y ^ (-(⌈p.gapArgument κ Y⌉₊ : ℝ)) ≤ p.atomDelta κ Y := by
    rw [rpow_def_of_pos (p.base_pos Y)]
    apply (exp_le_exp.mpr (show log (p.base Y) * -(⌈p.gapArgument κ Y⌉₊ : ℝ) ≤
      log (p.atomDelta κ Y) by nlinarith)).trans_eq (exp_log hδ)
  unfold selectedRatio atomK
  rw [neg_add, rpow_add (p.base_pos Y)]
  simpa only [neg_mul] using mul_le_mul_of_nonneg_right hn
    (rpow_nonneg (p.base_pos Y).le (-(2 * p.totalWeight Y + 3) * L0 d Y))

/-- exact cancellation of delta and the lower
coefficient envelope in any exponential target term.
-/
theorem power_div_widthScale (κ E : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    p.base Y ^ E / p.widthScale κ Y =
      (p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
        p.base Y ^ (E + p.totalWeight Y * L0 d Y) / log (p.base Y) := by
  unfold widthScale rhoMin atomDelta cellWidth
  rw [show (-1 / (2 * κ)) = -(1 / (2 * κ)) by ring,
    rpow_neg (Nat.cast_nonneg (p.cellH Y)), div_mul_eq_div_div,
    div_mul_eq_div_div, ← rpow_sub (p.base_pos Y), sub_neg_eq_add, div_inv_eq_mul]
  ring

/-- both coefficient envelopes combine into
twice the total weighted radius, exactly.
-/
theorem rhoMax_power_div_widthScale (κ E : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    (p.rhoMax Y * p.base Y ^ E) / p.widthScale κ Y =
      (p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
        p.base Y ^ (2 * p.totalWeight Y * L0 d Y + 1 + E) / log (p.base Y) := by
  unfold rhoMax
  rw [← rpow_add (p.base_pos Y), p.power_div_widthScale κ _ hH]
  congr 2
  congr 1
  ring

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot

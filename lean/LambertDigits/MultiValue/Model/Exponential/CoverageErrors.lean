import LambertDigits.MultiValue.Model.Exponential.CoverageRounding

/-! # Explicit vanishing losses in full-card coverage

these quantities retain the corrected local
mass constant and a single reserve constant valid for every pivot.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter Real
open scoped Classical Topology

def fullCoverageModelLoss (angleMax c rho H L0 : ℝ) : ℝ :=
  14 * angleMax / (rho * H) + exp (-(c / (4 * angleMax)) * (rho * L0)) +
    16 * angleMax / (rho * H * c)

def fullCoverageMaskLoss (cReserve pout rho step : ℝ) : ℝ :=
  pout * rho * step + pout / cReserve

/-- A fixed upper angle bound controls all actual cell occupancy
losses uniformly, even when the independent pivot changes. -/
theorem full_cell_model_loss_le {angleMax c rho H L0 K : ℝ}
    (hangle : 0 < angleMax) (hc : 0 < c) (hr : 0 < rho) (hH : 0 < H)
    (hL0 : 0 ≤ L0) (hK : H / (2 * angleMax) ≤ K) :
    7 / (K * rho) + exp (-(K * rho / 2 * L0 * c / H)) + 8 / (K * rho * c) ≤
      fullCoverageModelLoss angleMax c rho H L0 := by
  have hm : rho * H / (2 * angleMax) ≤ K * rho := by
    calc
      _ = (H / (2 * angleMax)) * rho := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hr.le
  have hfirst : 7 / (K * rho) ≤ 14 * angleMax / (rho * H) := by
    calc
      _ ≤ 7 / (rho * H / (2 * angleMax)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by field_simp; ring
  have hlast : 8 / (K * rho * c) ≤ 16 * angleMax / (rho * H * c) := by
    calc
      _ ≤ 8 / ((rho * H / (2 * angleMax)) * c) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hm hc.le)
      _ = _ := by field_simp; ring
  have he : c / (4 * angleMax) * (rho * L0) ≤ K * rho / 2 * L0 * c / H := by
    have hh := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ L0 * c / (2 * H))
    calc
      _ = (rho * H / (2 * angleMax)) * (L0 * c / (2 * H)) := by
        field_simp [hH.ne', hangle.ne']
        <;> ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hexp := exp_le_exp.mpr (neg_le_neg he)
  simpa only [fullCoverageModelLoss, neg_mul] using add_le_add (add_le_add hfirst hexp) hlast

/-- The real-spacing floor contributes at most one reserve-normalized
mask loss, with the same member-out probability used at every site. -/
theorem full_mask_cost_le {cReserve pout rho H step blocks : ℝ}
    (hc : 0 < cReserve) (hp : 0 ≤ pout) (hr : 0 < rho) (hH : 0 < H)
    (hblocks : blocks * step ≤ H) :
    (1 + blocks / (cReserve * rho * H)) * rho * pout * step ≤
      fullCoverageMaskLoss cReserve pout rho step := by
  have hfrac : blocks * step / H ≤ 1 := (div_le_one hH).mpr hblocks
  calc
    _ = pout * rho * step + (pout / cReserve) * (blocks * step / H) := by
      field_simp [hc.ne', hr.ne', hH.ne']
      <;> ring
    _ ≤ pout * rho * step + (pout / cReserve) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac (div_nonneg hp hc.le))
    _ = _ := by rw [mul_one]; rfl

/-- Both complete-vector occupancy losses tend to zero from the true
reserve and bottom expected-size limits. -/
theorem fullCoverageModelLoss_tendsto_zero (rho H L0 : ℕ → ℝ)
    {angleMax c : ℝ} (hangle : 0 < angleMax) (hc : 0 < c)
    (hreserve : Tendsto (fun Y => rho Y * H Y) atTop atTop)
    (hbottom : Tendsto (fun Y => rho Y * L0 Y) atTop atTop) :
    Tendsto (fun Y => fullCoverageModelLoss angleMax c (rho Y) (H Y) (L0 Y)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun Y => 1 / (rho Y * H Y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hreserve
  have hfirst := hinv.const_mul (14 * angleMax)
  have hlast := hinv.const_mul (16 * angleMax / c)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hbottom.const_mul_atTop (div_pos hc (by positivity : 0 < 4 * angleMax)))
  have h := (hfirst.add hexp).add hlast
  simp only [mul_zero, zero_add, add_zero] at h
  apply h.congr'
  filter_upwards with Y
  dsimp only [Function.comp_def, fullCoverageModelLoss]
  ring

theorem fullCoverageMaskLoss_tendsto_zero (pout rho step : ℕ → ℝ) (cReserve : ℝ)
    (hfirst : Tendsto (fun Y => pout Y * rho Y * step Y) atTop (𝓝 0))
    (hsecond : Tendsto pout atTop (𝓝 0)) :
    Tendsto (fun Y => fullCoverageMaskLoss cReserve (pout Y) (rho Y) (step Y))
      atTop (𝓝 0) := by
  simpa only [fullCoverageMaskLoss, zero_div, add_zero] using
    hfirst.add (hsecond.div_const cReserve)

/-- A nonnegative vanishing error stays negligible after division by
the adaptively varying angle, using a fixed positive lower bound. -/
theorem vanishing_div_angle (error angle : ℕ → ℝ) {angleMin : ℝ} (hmin : 0 < angleMin)
    (herror : Tendsto error atTop (𝓝 0)) (hnonneg : ∀ᶠ Y in atTop, 0 ≤ error Y)
    (hangle : ∀ᶠ Y in atTop, angleMin ≤ angle Y) :
    Tendsto (fun Y => error Y / angle Y) atTop (𝓝 0) := by
  have hu := herror.div_const angleMin
  simp only [zero_div] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [hnonneg, hangle] with Y he ha
    exact div_nonneg he (hmin.trans_le ha).le
  · filter_upwards [hnonneg, hangle] with Y he ha
    exact div_le_div_of_nonneg_left he hmin ha

#print axioms full_cell_model_loss_le
#print axioms full_mask_cost_le
#print axioms fullCoverageModelLoss_tendsto_zero

end LambertDigits.MultiValue.Model.Exponential

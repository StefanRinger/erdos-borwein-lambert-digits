import LambertDigits.Normality.Divergence.Exponential.CoverageErrors

/-!
# Quantitative coverage losses without a fixed parameter schedule

These are the explicit model and membership losses.
The scales are arguments, so the optimized dilation choice is allowed.
-/

noncomputable section
open Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse

namespace LambertDigits.Rates

def coverageModelLoss (angle rho : ℝ) (H L0 : ℕ) : ℝ :=
  14 * angle / (rho * H) +
    exp (-(centralPoissonConstant / (4 * angle)) * (rho * L0)) +
    16 * angle / (rho * H * centralPoissonConstant)

def coverageReserve (angle rho : ℝ) (H : ℕ) : ℝ :=
  paperReserveConstant angle * rho * H

def coverageMaskLoss (angle rho pout : ℝ) (step : ℕ) : ℝ :=
  pout * rho * step + pout / paperReserveConstant angle

theorem coverageReserve_pos {angle rho : ℝ} {H : ℕ}
    (ha : 0 < angle) (hr : 0 < rho) (hH : 0 < H) :
    0 < coverageReserve angle rho H :=
  mul_pos (mul_pos (paperReserveConstant_pos ha) hr) (Nat.cast_pos.mpr hH)

/-- The exact single-cell model loss is uniformly bounded by the stated
three explicit terms. -/
theorem cell_model_loss_le {angle rho : ℝ} {H L0 K : ℕ}
    (ha : 0 < angle) (hr : 0 < rho) (hH : 0 < H)
    (hK : (H : ℝ) / (2 * angle) ≤ K) :
    7 / ((K : ℝ) * rho) +
      exp (-(((K : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / H)) +
      8 / (((K : ℝ) * rho) * centralPoissonConstant) ≤ coverageModelLoss angle rho H L0 := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hc := centralPoissonConstant_pos
  have hm : rho * (H : ℝ) / (2 * angle) ≤ (K : ℝ) * rho := by
    calc
      _ = ((H : ℝ) / (2 * angle)) * rho := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hr.le
  have hfirst : 7 / ((K : ℝ) * rho) ≤ 14 * angle / (rho * H) := by
    calc
      _ ≤ 7 / (rho * H / (2 * angle)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by field_simp; ring
  have hlast : 8 / (((K : ℝ) * rho) * centralPoissonConstant) ≤
      16 * angle / (rho * H * centralPoissonConstant) := by
    calc
      _ ≤ 8 / ((rho * H / (2 * angle)) * centralPoissonConstant) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hm hc.le)
      _ = _ := by field_simp; ring
  have hexponent : (centralPoissonConstant / (4 * angle)) * (rho * (L0 : ℝ)) ≤
      ((K : ℝ) * rho) / 2 * (L0 : ℝ) * centralPoissonConstant / H := by
    have hh := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (L0 : ℝ) * centralPoissonConstant / (2 * (H : ℝ)))
    calc
      _ = (rho * H / (2 * angle)) *
          ((L0 : ℝ) * centralPoissonConstant / (2 * (H : ℝ))) := by
        field_simp [hHr.ne', ha.ne']
        <;> ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hexp := exp_le_exp.mpr (neg_le_neg hexponent)
  simpa only [coverageModelLoss, neg_mul] using add_le_add (add_le_add hfirst hexp) hlast

/-- The membership loss keeps the optimized block step explicit. -/
theorem coverage_mask_cost_le {angle rho pout : ℝ} {H step : ℕ}
    (ha : 0 < angle) (hr : 0 < rho) (hH : 0 < H) (hp : 0 ≤ pout) :
    (1 + ((H / step : ℕ) : ℝ) / coverageReserve angle rho H) * rho * pout * step ≤
      coverageMaskLoss angle rho pout step := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hc := paperReserveConstant_pos ha
  have hmul : ((H / step : ℕ) : ℝ) * (step : ℝ) ≤ H := by
    exact_mod_cast Nat.div_mul_le_self H step
  have hfrac : (((H / step : ℕ) : ℝ) * (step : ℝ)) / H ≤ 1 :=
    (div_le_one hHr).mpr hmul
  calc
    _ = pout * rho * (step : ℝ) + (pout / paperReserveConstant angle) *
        ((((H / step : ℕ) : ℝ) * (step : ℝ)) / H) := by
      unfold coverageReserve
      field_simp
      <;> ring
    _ ≤ pout * rho * (step : ℝ) + (pout / paperReserveConstant angle) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac (div_nonneg hp hc.le))
    _ = _ := by rw [mul_one]; rfl

#print axioms cell_model_loss_le
#print axioms coverage_mask_cost_le

end LambertDigits.Rates

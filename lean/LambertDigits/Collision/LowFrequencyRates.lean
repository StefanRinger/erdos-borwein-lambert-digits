import LambertDigits.Collision.GlobalRates

/-!
# Model errors summed over all gaps vanish

Source rounding is made uniform by `1/sqrt X`. The envelope costs
w/L₀ in the main term; a factor H occurs only in the coupling remainder.
Every majorant defined here depends exclusively on the outer X.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def modelSumsRate (X : ℝ) : ℝ :=
  (H X : ℝ) * (16 / lambda X ^ 4 + 1 / Real.sqrt X)

theorem model_sums_rate_nonneg (X : ℝ) : 0 ≤ modelSumsRate X := by
  unfold modelSumsRate
  positivity

theorem model_sums_rate_u_le {X u : ℝ} (hX : 0 < Real.sqrt X) (hu : Real.sqrt X ≤ u) :
    (H X : ℝ) * (16 / lambda X ^ 4 + 1 / u) ≤ modelSumsRate X := by
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (one_div_le_one_div_of_le hX hu)) (Nat.cast_nonneg _)

theorem H_div_lambda_four_tendsto :
    Tendsto (fun X => (H X : ℝ) / lambda X ^ 4) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => 2 / lambda X ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp lambda_tendsto)
  apply squeeze_zero' (Eventually.of_forall (fun X => by positivity)) _ ht
  filter_upwards [eventually_H_le_two_sq, lambda_tendsto.eventually_gt_atTop 0]
    with X hH hlam
  calc
    _ ≤ (2 * lambda X ^ 2) / lambda X ^ 4 :=
      div_le_div_of_nonneg_right hH (pow_nonneg hlam.le 4)
    _ = 2 / lambda X ^ 2 := by field_simp

theorem model_sums_rate_tendsto : Tendsto modelSumsRate atTop (𝓝 0) := by
  have hh := (H_div_lambda_four_tendsto.const_mul 16).add H_div_sqrt_tendsto
  have ht : Tendsto (fun X => 16 * ((H X : ℝ) / lambda X ^ 4) +
      (H X : ℝ) / Real.sqrt X) atTop (𝓝 0) := by simpa using hh
  apply ht.congr'
  filter_upwards [] with X
  unfold modelSumsRate
  ring

theorem inv_L₀_tendsto : Tendsto (fun X => (L₀ X)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp L₀_tendsto

theorem w_div_L₀_sq_tendsto :
    Tendsto (fun X => (w X : ℝ) / (L₀ X) ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => ((w X : ℝ) / L₀ X) * (L₀ X)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using w_div_L₀_tendsto.mul inv_L₀_tendsto
  apply ht.congr'
  filter_upwards [] with X
  simp only [div_eq_mul_inv]
  ring

theorem eventually_w_le_L₀ : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ L₀ X := by
  filter_upwards [L₀_tendsto.eventually_gt_atTop 0,
    w_div_L₀_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with X hL hw
  exact ((div_lt_one hL).mp hw).le

/-- A single outer majorant for the remainder envelope, model coupling,
source rounding and global exception. -/
def lowModelError (CK CR X : ℝ) : ℝ :=
  (3 * CR) * ((w X : ℝ) / L₀ X) +
    (CR * ((w X : ℝ) / (L₀ X) ^ 2)) * modelSumsRate X +
    (CK / L₀ X) * modelSumsRate X +
    (2 * CK) * ((H X : ℝ) * globalBeta X / L₀ X)

theorem low_model_error_tendsto (CK CR : ℝ) :
    Tendsto (lowModelError CK CR) atTop (𝓝 0) := by
  have h1 := w_div_L₀_tendsto.const_mul (3 * CR)
  have h2 := (w_div_L₀_sq_tendsto.const_mul CR).mul model_sums_rate_tendsto
  have h3 : Tendsto (fun X => (CK / L₀ X) * modelSumsRate X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (inv_L₀_tendsto.const_mul CK).mul model_sums_rate_tendsto
  have h4 := H_mul_globalBeta_div_L₀_tendsto.const_mul (2 * CK)
  unfold lowModelError
  simpa only [mul_zero, add_zero] using ((h1.add h2).add h3).add h4

#print axioms H_div_lambda_four_tendsto
#print axioms low_model_error_tendsto

end LambertDigits.Collision

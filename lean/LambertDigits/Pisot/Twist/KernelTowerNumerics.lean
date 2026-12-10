import LambertDigits.Pisot.Transfer.ActiveTowerNumerics

/-! # The geometric tower conditions with a fixed weight magnitude K -/

noncomputable section
open Filter Real LambertDigits.Pisot.Transfer
open scoped Topology

namespace LambertDigits.Pisot.Twist

theorem eventually_twist_tower_numerics {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) (K : ℝ)
    {C_T gap : ℝ} (hCT : 0 < C_T) (hgap : 0 < gap) :
    ∀ᶠ Y : ℝ in atTop,
      (C_T * betaPivotWeight β (activeK f C hC β Y) +
        (β / (β - 1)) *
          ((2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y)) * K) *
            betaPivotWeight β (activeK f C hC β Y) < 1) ∧
      ((β / (β - 1)) *
          ((2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y)) * K) *
            betaPivotWeight β (activeK f C hC β Y) < gap) := by
  have hβ0 : 0 < β := by linarith
  have hk : Tendsto (fun Y => betaPivotWeight β (activeK f C hC β Y)) atTop (𝓝 0) := by
    simpa only [betaPivotWeight_eq_rpow hβ0] using beta_neg_active_k_tendsto hβ hC hdiv
  have hTk : Tendsto (fun Y => (activeT f C hC Y : ℝ) *
      betaPivotWeight β (activeK f C hC β Y)) atTop (𝓝 0) := by
    simpa only [betaPivotWeight_eq_rpow hβ0] using
      active_t_mul_beta_neg_k_tendsto hβ hC hbound hdiv
  have hsize : Tendsto (fun Y => ((β / (β - 1)) * 2 * K) *
      ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hTk.const_mul ((β / (β - 1)) * 2 * K)
  have hnum : Tendsto (fun Y => C_T * betaPivotWeight β (activeK f C hC β Y) +
      ((β / (β - 1)) * 2 * K) *
        ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hk.const_mul C_T).add hsize
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_gt_atTop 0,
    hnum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hsize.eventually (gt_mem_nhds hgap)] with Y hmu hnumY hsizeY
  have hN : 2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y) =
      2 * (activeT f C hC Y : ℝ) := by
    rw [mul_assoc, active_poisson_nu_mul_sqrt hmu]
  rw [hN]
  constructor
  · calc
      _ = C_T * betaPivotWeight β (activeK f C hC β Y) +
          ((β / (β - 1)) * 2 * K) *
            ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)) := by ring
      _ < 1 := hnumY
  · calc
      _ = ((β / (β - 1)) * 2 * K) *
          ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)) := by ring
      _ < gap := hsizeY

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.eventually_twist_tower_numerics

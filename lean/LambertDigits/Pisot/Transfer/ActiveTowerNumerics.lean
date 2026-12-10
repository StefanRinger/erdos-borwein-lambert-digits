import LambertDigits.Pisot.Transfer.AdditiveTargetTower
import LambertDigits.Pisot.Transfer.ActivePivotRates

/-!
# The concrete geometric conditions of the active pivots

The Poisson radius is rounded precisely to T. Both geometric tower
conditions hold at every sufficiently large scale, uniformly over all
admissible positive and negative prime values.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem betaPivotWeight_eq_rpow {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    betaPivotWeight β k = β ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg hβ.le, Real.rpow_natCast]
  simp only [betaPivotWeight, one_div]

theorem int_abs_cast_ge_one {c : ℤ} (hc : c ≠ 0) : 1 ≤ |(c : ℝ)| := by
  have hpos : (0 : ℤ) < |c| := abs_pos.mpr hc
  have h : (1 : ℤ) ≤ |c| := by omega
  exact_mod_cast h

theorem eventually_active_tower_numerics {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f)
    {C_T gap : ℝ} (hCT : 0 < C_T) (hgap : 0 < gap) :
    ∀ᶠ Y : ℝ in atTop, ∀ c : ℤ, c ≠ 0 → |(c : ℝ)| ≤ C →
      ((C_T / |(c : ℝ)|) * betaPivotWeight β (activeK f C hC β Y) +
        (β / (β - 1)) *
          (2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y)) *
            betaPivotWeight β (activeK f C hC β Y) < 1) ∧
      ((β / (β - 1)) *
          (2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y)) *
            betaPivotWeight β (activeK f C hC β Y) < gap / |(c : ℝ)|) := by
  have hβ0 : 0 < β := by linarith
  have hC0 : 0 < C := by linarith
  have hk : Tendsto (fun Y => betaPivotWeight β (activeK f C hC β Y)) atTop (𝓝 0) := by
    simpa only [betaPivotWeight_eq_rpow hβ0] using beta_neg_active_k_tendsto hβ hC hdiv
  have hTk : Tendsto (fun Y => (activeT f C hC Y : ℝ) *
      betaPivotWeight β (activeK f C hC β Y)) atTop (𝓝 0) := by
    simpa only [betaPivotWeight_eq_rpow hβ0] using
      active_t_mul_beta_neg_k_tendsto hβ hC hbound hdiv
  have hsize : Tendsto (fun Y => ((β / (β - 1)) * 2) *
      ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hTk.const_mul ((β / (β - 1)) * 2)
  have hnum : Tendsto (fun Y => C_T * betaPivotWeight β (activeK f C hC β Y) +
      ((β / (β - 1)) * 2) *
        ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hk.const_mul C_T).add hsize
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_gt_atTop 0,
    hnum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hsize.eventually (gt_mem_nhds (div_pos hgap hC0))] with Y hmu hnumY hsizeY
  intro c hc hcC
  have habs : 1 ≤ |(c : ℝ)| := int_abs_cast_ge_one hc
  have habs0 : 0 < |(c : ℝ)| := by linarith
  have hscale : C_T / |(c : ℝ)| ≤ C_T := div_le_self hCT.le habs
  have hN : 2 * activePoissonNu f C hC Y * sqrt (activeModelMass f C hC Y) =
      2 * (activeT f C hC Y : ℝ) := by
    rw [mul_assoc, active_poisson_nu_mul_sqrt hmu]
  rw [hN]
  constructor
  · calc
      _ ≤ C_T * betaPivotWeight β (activeK f C hC β Y) +
          (β / (β - 1)) * (2 * (activeT f C hC Y : ℝ)) *
            betaPivotWeight β (activeK f C hC β Y) :=
        add_le_add (mul_le_mul_of_nonneg_right hscale
          (betaPivotWeight_pos hβ0 _).le) le_rfl
      _ = C_T * betaPivotWeight β (activeK f C hC β Y) +
          ((β / (β - 1)) * 2) *
            ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)) := by ring
      _ < 1 := hnumY
  · calc
      _ = ((β / (β - 1)) * 2) *
          ((activeT f C hC Y : ℝ) * betaPivotWeight β (activeK f C hC β Y)) := by ring
      _ < gap / C := hsizeY
      _ ≤ gap / |(c : ℝ)| := div_le_div_of_nonneg_left hgap.le habs0 hcC

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_active_tower_numerics

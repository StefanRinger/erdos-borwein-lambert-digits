import LambertDigits.Pisot.Transfer.ActiveModelParameter

/-!
# Rounded central Poisson radius and active pivot rates

The radius T is first rounded upward. The existing central Poisson kernel
is applied with ν_eff = T/√μ to precisely this event.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def activeT (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) : ℕ :=
  ⌈activeNu f Y * Real.sqrt (activeModelMass f C hC Y)⌉₊

def activeL0 (f : ℕ → ℤ) (Y : ℝ) : ℕ :=
  ⌈activeNu f Y ^ (9 / 10 : ℝ)⌉₊

def activeK (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) : ℕ :=
  ⌈Real.logb β (activeT f C hC Y : ℝ)⌉₊ + activeL0 f Y

def activePoissonNu (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) : ℝ :=
  (activeT f C hC Y : ℝ) / Real.sqrt (activeModelMass f C hC Y)

theorem active_poisson_nu_mul_sqrt {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C}
    (hmu : 0 < activeModelMass f C hC Y) :
    activePoissonNu f C hC Y * Real.sqrt (activeModelMass f C hC Y) =
      (activeT f C hC Y : ℝ) :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr hmu).ne'

theorem active_poisson_nu_ge_nu {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C}
    (hmu : 0 < activeModelMass f C hC Y) :
    activeNu f Y ≤ activePoissonNu f C hC Y := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hmu)).mpr
  exact Nat.le_ceil _

theorem mem_active_poisson_central {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C}
    (hmu : 0 < activeModelMass f C hC Y) (n : ℕ) :
    n ∈ LambertDigits.Foundations.Entropy.poissonCentral (activeModelMass f C hC Y) (activePoissonNu f C hC Y) ↔
      |(n : ℝ) - activeModelMass f C hC Y| ≤ (activeT f C hC Y : ℝ) := by
  rw [LambertDigits.Foundations.Entropy.mem_poisson_central, active_poisson_nu_mul_sqrt hmu]

theorem active_poisson_atom {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C}
    (hmu : 1 ≤ activeModelMass f C hC Y) (hnu : 2 ≤ activeNu f Y) (n : ℕ) :
    LambertDigits.Foundations.Entropy.poissonCentralWeight (activeModelMass f C hC Y)
      (activePoissonNu f C hC Y) n ≤ 6 / Real.sqrt (activeModelMass f C hC Y) :=
  LambertDigits.Foundations.Entropy.poisson_central_atom hmu
    (hnu.trans (active_poisson_nu_ge_nu (by linarith))) n

theorem active_poisson_loss {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C}
    (hmu : 0 < activeModelMass f C hC Y) (hnu : 0 < activeNu f Y) :
    1 - LambertDigits.Foundations.Entropy.poissonCentralMass (activeModelMass f C hC Y)
      (activePoissonNu f C hC Y) ≤ 1 / activeNu f Y ^ (2 : ℕ) := by
  have hnuge := active_poisson_nu_ge_nu hmu
  exact (LambertDigits.Foundations.Entropy.poisson_central_loss hmu (hnu.trans_le hnuge)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos hnu)
      (pow_le_pow_left₀ hnu.le hnuge 2))

/-- A reusable rounding adapter; the entire logarithmic rounding error tends
to zero before division by any larger scale. -/
theorem log_natCeil_sub_log_tendsto {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun Y => Real.log (⌈w Y⌉₊ : ℝ) - Real.log (w Y)) atTop (𝓝 0) := by
  have hself : Tendsto (fun Y => w Y / w Y) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually_gt_atTop 0] with Y hY
    exact (div_self hY.ne').symm
  have hratio := LambertDigits.Foundations.Entropy.natCeil_rate hw hself (hw.eventually_ge_atTop 0)
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  simp only [Real.log_one] at hlog
  apply hlog.congr'
  filter_upwards [hw.eventually_gt_atTop 0] with Y hY
  have hc : (0 : ℝ) < (⌈w Y⌉₊ : ℝ) := hY.trans_le (Nat.le_ceil _)
  exact Real.log_div hc.ne' hY.ne'

theorem active_l0_div_nu_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeL0 f Y : ℝ) / activeNu f Y) atTop (𝓝 0) := by
  have hX := Real.tendsto_exp_atTop.comp
    (Real.tendsto_exp_atTop.comp (active_mass_tendsto_at_top hdiv))
  have h := LambertDigits.Foundations.Entropy.ExampleParameters.L0_div_nu_tendsto.comp hX
  simpa only [LambertDigits.Foundations.Entropy.ExampleParameters.L0, LambertDigits.Foundations.Entropy.ExampleParameters.nu,
    LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda, Real.log_exp,
    activeL0, activeNu, Function.comp_def] using h

theorem active_log_nu_div_nu_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => Real.log (activeNu f Y) / activeNu f Y) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (active_nu_tendsto hdiv)

theorem active_raw_width_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => activeNu f Y * Real.sqrt (activeModelMass f C hC Y)) atTop atTop :=
  (active_nu_tendsto hdiv).atTop_mul_atTop₀
    (Real.tendsto_sqrt_atTop.comp (active_model_mass_tendsto hC hbound hdiv))

theorem active_t_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) : Tendsto (activeT f C hC) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (active_raw_width_tendsto hC hbound hdiv)

/-- The rounded radius, not the unrounded proxy, has logarithmic rate one half. -/
theorem log_active_t_div_nu_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => Real.log (activeT f C hC Y : ℝ) / activeNu f Y)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hraw : Tendsto (fun Y =>
      Real.log (activeNu f Y * Real.sqrt (activeModelMass f C hC Y)) / activeNu f Y)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (active_log_nu_div_nu_tendsto hdiv).add
      ((log_active_model_mass_ratio_tendsto hC hbound hdiv).div_const 2)
    norm_num at h
    apply h.congr'
    filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0,
      (active_model_mass_tendsto hC hbound hdiv).eventually_gt_atTop 0] with Y hnu hmu
    rw [Real.log_mul hnu.ne' (Real.sqrt_pos.mpr hmu).ne', Real.log_sqrt hmu.le]
    change Real.log (activeNu f Y) / activeNu f Y +
      Real.log (activeModelMass f C hC Y) / activeNu f Y / 2 = _
    ring
  have herr := (log_natCeil_sub_log_tendsto (active_raw_width_tendsto hC hbound hdiv)).mul
    (tendsto_inv_atTop_zero.comp (active_nu_tendsto hdiv))
  have h := herr.add hraw
  norm_num at h
  apply h.congr'
  exact Eventually.of_forall (fun Y => by dsimp only [activeT]; ring)

end LambertDigits.Pisot.Transfer

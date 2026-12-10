import LambertDigits.Arithmetic.Model.Parameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Boundary ratios and normalized error parameters

The statements hold along all real output scales. Besides the limit
forms, the required thresholds are stated explicitly.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.PaperParameter

theorem x0_div_ell_tendsto :
    Tendsto (fun Y => (x0 Y : ℝ) / ell Y) atTop (𝓝 0) := by
  have h := (x0_div_lambda_tendsto.mul
    (tendsto_inv_atTop_zero.comp lambda_tendsto)).div
    ell_div_lambda_sq_tendsto (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    ell_tendsto.eventually_ge_atTop 1] with Y hl he
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  change ((x0 Y : ℝ) / lambda Y * (lambda Y)⁻¹) /
    ((ell Y : ℝ) / lambda Y ^ 2) = (x0 Y : ℝ) / ell Y
  field_simp

theorem eventually_x0_lt_ell : ∀ᶠ Y : ℝ in atTop, x0 Y < ell Y := by
  have hr := (tendsto_order.mp x0_div_ell_tendsto).2 1 (by norm_num)
  filter_upwards [hr, ell_tendsto.eventually_ge_atTop 1] with Y hratio he
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast he
  have hx : (x0 Y : ℝ) < ell Y := by
    simpa using (div_lt_iff₀ hepos).mp hratio
  exact_mod_cast hx

theorem normalization_tendsto :
    Tendsto (fun Y => (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add x0_div_ell_tendsto).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub x0_div_ell_tendsto) (by norm_num)
  simp only [add_zero, sub_zero, div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [eventually_x0_lt_ell] with Y hm
  have he0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))
  have hd0 : (ell Y : ℝ) - x0 Y ≠ 0 := by
    have hh : (x0 Y : ℝ) < ell Y := by exact_mod_cast hm
    linarith
  change (1 + (x0 Y : ℝ) / ell Y) / (1 - (x0 Y : ℝ) / ell Y) =
    (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ)
  rw [LPrime, Nat.cast_add, Nat.cast_sub hm.le]
  field_simp

theorem normalization_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      x0 Y < ell Y ∧ (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 1 + ε := by
  have hq := (tendsto_order.mp normalization_tendsto).2 (1 + ε) (by linarith)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp (eventually_x0_lt_ell.and hq)
  refine ⟨max 1 Y1, le_max_left _ _, ?_⟩
  intro Y hY
  obtain ⟨hm, hq⟩ := hY1 Y ((le_max_right _ _).trans hY)
  exact ⟨hm, hq.le⟩

theorem w_div_nu_sq_tendsto :
    Tendsto (fun Y => (w Y : ℝ) / nu Y ^ 2) atTop (𝓝 1) :=
  tendsto_nat_ceil_div_atTop.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp nu_tendsto)

theorem log_w_le (Y : ℝ) (hν : 1 ≤ nu Y) :
    Real.log (w Y + 1) ≤ 3 * Real.log (2 + nu Y) := by
  have hw : (w Y : ℝ) < nu Y ^ 2 + 1 := by
    exact Nat.ceil_lt_add_one (sq_nonneg _)
  have hbase : 0 < 2 + nu Y := by linarith
  have hbound : (w Y : ℝ) + 1 ≤ (2 + nu Y) ^ 3 := by
    nlinarith [sq_nonneg (nu Y), mul_nonneg (by linarith : 0 ≤ nu Y) (sq_nonneg (nu Y))]
  have hlog := Real.log_le_log (by positivity : 0 < (w Y : ℝ) + 1) hbound
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- A concrete lower bound for the rounded dilation parameter. -/
theorem log_D_lower (Y : ℝ) (hν : 16 ≤ nu Y) :
    Real.sqrt (nu Y) / 2 ≤ Real.log (D Y) := by
  have hn : 0 ≤ nu Y := by linarith
  have hs := Real.sqrt_nonneg (nu Y)
  have hs4 : 4 ≤ Real.sqrt (nu Y) := by nlinarith [Real.sq_sqrt hn]
  have hexp : 2 ≤ Real.exp (Real.sqrt (nu Y)) := by
    nlinarith [Real.add_one_le_exp (Real.sqrt (nu Y))]
  have hfloor := Nat.lt_floor_add_one (Real.exp (Real.sqrt (nu Y)))
  change Real.exp (Real.sqrt (nu Y)) < (D Y : ℝ) + 1 at hfloor
  have hhalf : Real.exp (Real.sqrt (nu Y)) / 2 ≤ (D Y : ℝ) := by linarith
  have hl := Real.log_le_log (by positivity : 0 < Real.exp (Real.sqrt (nu Y)) / 2) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp] at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

def rhoMajorant (Y : ℝ) : ℝ := (Real.log (D Y)) ^ (-1 / 16 : ℝ)

theorem rho_majorant_nonneg (Y : ℝ) : 0 ≤ rhoMajorant Y := by
  apply Real.rpow_nonneg
  apply Real.log_nonneg
  exact_mod_cast D_pos Y

theorem rho_majorant_le (Y : ℝ) (hν : 16 ≤ nu Y) :
    rhoMajorant Y ≤ 2 * (nu Y) ^ (-1 / 32 : ℝ) := by
  have hn : 0 ≤ nu Y := by linarith
  have hs : 0 < Real.sqrt (nu Y) := Real.sqrt_pos.mpr (by linarith)
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.sqrt (nu Y) / 2)
    (log_D_lower Y hν) (by norm_num : (-1 / 16 : ℝ) ≤ 0)
  change rhoMajorant Y ≤ _ at hp
  have heq : (Real.sqrt (nu Y) / 2) ^ (-1 / 16 : ℝ) =
      (nu Y) ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := by
    rw [Real.div_rpow hs.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
    norm_num only [show (1 / 2 : ℝ) * (-1 / 16) = -1 / 32 by norm_num]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
  have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
    simpa using h
  rw [heq] at hp
  calc
    rhoMajorant Y ≤ (nu Y) ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := hp
    _ ≤ (nu Y) ^ (-1 / 32 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hn _)
    _ = _ := by ring

theorem log_shift_le_twice (Y : ℝ) (hν : 2 ≤ nu Y) :
    Real.log (2 + nu Y) ≤ 2 * Real.log (nu Y) := by
  have hbound : 2 + nu Y ≤ nu Y ^ 2 := by nlinarith
  have h := Real.log_le_log (by linarith : 0 < 2 + nu Y) hbound
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem log_nu_pow_div_tendsto (r : ℝ) (hr : 0 < r) (k : ℕ) :
    Tendsto (fun Y => (Real.log (nu Y)) ^ k / (nu Y) ^ r) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast, Function.comp_def] using h.comp nu_tendsto

theorem log_w_nonneg (Y : ℝ) : 0 ≤ Real.log (w Y + 1) := by
  apply Real.log_nonneg
  have hw : (0 : ℝ) ≤ w Y := Nat.cast_nonneg _
  linarith

theorem codegree_budget_rate_bound (Y : ℝ) (hν : 16 ≤ nu Y)
    (hlog : 1 ≤ Real.log (nu Y)) :
    (2 * B1 Y + 1) * rhoMajorant Y * Real.log (w Y + 1) ≤
      108 * ((Real.log (nu Y)) ^ 3 / (nu Y) ^ (1 / 32 : ℝ)) := by
  have hn : 0 ≤ nu Y := by linarith
  have hl : 0 ≤ Real.log (nu Y) := by linarith
  have hs0 : 0 ≤ Real.log (2 + nu Y) := Real.log_nonneg (by linarith)
  have hshift := log_shift_le_twice Y (by linarith)
  have hB : B1 Y ≤ 4 * (Real.log (nu Y)) ^ 2 := by
    unfold B1
    nlinarith
  have hc : 2 * B1 Y + 1 ≤ 9 * (Real.log (nu Y)) ^ 2 := by nlinarith
  have hw : Real.log (w Y + 1) ≤ 6 * Real.log (nu Y) := by
    have h := log_w_le Y (by linarith)
    linarith
  have hr := rho_majorant_le Y hν
  have hb := mul_le_mul (mul_le_mul hc hr (rho_majorant_nonneg Y) (by positivity))
    hw (log_w_nonneg Y) (by positivity)
  calc
    _ ≤ (9 * (Real.log (nu Y)) ^ 2) * (2 * (nu Y) ^ (-1 / 32 : ℝ)) *
        (6 * Real.log (nu Y)) := hb
    _ = _ := by
      rw [show (-1 / 32 : ℝ) = -(1 / 32) by norm_num, Real.rpow_neg hn]
      ring

theorem codegree_budget_rate_tendsto :
    Tendsto (fun Y => (2 * B1 Y + 1) * rhoMajorant Y * Real.log (w Y + 1))
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall fun Y =>
      mul_nonneg (mul_nonneg (by unfold B1; positivity) (rho_majorant_nonneg Y))
        (log_w_nonneg Y)
  · filter_upwards [nu_tendsto.eventually_ge_atTop 16,
      (Real.tendsto_log_atTop.comp nu_tendsto).eventually_ge_atTop 1] with Y hn hl
    exact codegree_budget_rate_bound Y hn hl
  · simpa only [mul_zero] using
      (log_nu_pow_div_tendsto (1 / 32) (by norm_num) 3).const_mul 108

/-- Omitting the co-degree makes the entropy rate smaller still. -/
theorem budget_rate_tendsto :
    Tendsto (fun Y => rhoMajorant Y * Real.log (w Y + 1)) atTop (𝓝 0) := by
  apply squeeze_zero (g := fun Y => (2 * B1 Y + 1) * rhoMajorant Y * Real.log (w Y + 1))
  · intro Y
    exact mul_nonneg (rho_majorant_nonneg Y) (log_w_nonneg Y)
  · intro Y
    have hb : 0 ≤ B1 Y := sq_nonneg _
    have hr : 0 ≤ rhoMajorant Y * Real.log (w Y + 1) :=
      mul_nonneg (rho_majorant_nonneg Y) (log_w_nonneg Y)
    nlinarith
  · exact codegree_budget_rate_tendsto

theorem rho_majorant_le_one (Y : ℝ) (hν : 16 ≤ nu Y) : rhoMajorant Y ≤ 1 := by
  have hs : 4 ≤ Real.sqrt (nu Y) := by
    nlinarith [Real.sqrt_nonneg (nu Y), Real.sq_sqrt (by linarith : 0 ≤ nu Y)]
  have hd : 1 ≤ Real.log (D Y) := by linarith [log_D_lower Y hν]
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) hd
    (by norm_num : (-1 / 16 : ℝ) ≤ 0)
  simpa only [rhoMajorant, Real.one_rpow] using h

#print axioms normalization_threshold

end LambertDigits.Arithmetic.Model.PaperParameter

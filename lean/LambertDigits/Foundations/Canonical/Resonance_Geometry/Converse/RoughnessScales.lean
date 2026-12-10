import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth
import LambertDigits.Arithmetic.Model.ParameterRatios

/-! The actual roughness Euler product at the literal cutoff D. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

set_option backward.isDefEq.respectTransparency false

def varrho (Y : ℕ) : ℝ := ∏ p ∈ (D Y).primesLE, (1 - (p : ℝ)⁻¹)

theorem varrho_pos (Y : ℕ) : 0 < varrho Y :=
  PrimeGapNormality.Prime.eulerProdNat_pos (D Y)

theorem varrho_le_one (Y : ℕ) : varrho Y ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    exact (PrimeGapNormality.Prime.one_sub_inv_pos (Nat.prime_of_mem_primesLE hp)).le
  · intro p hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith

theorem log_D_upper (Y : ℕ) : Real.log (D Y : ℝ) ≤ Real.sqrt (nu Y) := by
  have hD := Real.log_le_log (Nat.cast_pos.mpr (D_pos Y))
    (Nat.floor_le (Real.exp_pos (Real.sqrt (nu Y))).le)
  simpa only [Real.log_exp, nu, lambda, LambertDigits.Arithmetic.Model.PaperParameter.nu] using hD

theorem log_D_lower_eventually :
    ∀ᶠ Y in atTop, Real.sqrt (nu Y) / 2 ≤ Real.log (D Y : ℝ) := by
  filter_upwards [nu_tendsto.eventually_ge_atTop 16] with Y hnu
  exact LambertDigits.Arithmetic.Model.PaperParameter.log_D_lower (Y : ℝ) hnu

theorem varrho_bounds_eventually :
    ∀ᶠ Y in atTop, Real.exp (-30) / Real.sqrt (nu Y) ≤ varrho Y ∧
      varrho Y ≤ 2 / Real.sqrt (nu Y) := by
  filter_upwards [D_tendsto.eventually_ge_atTop 16,
    nu_tendsto.eventually_gt_atTop 0, log_D_lower_eventually] with Y hD hnu hloglo
  have hDr : (16 : ℝ) ≤ D Y := by exact_mod_cast hD
  have hm := PrimeGapNormality.Prime.eulerProd_two_sided hDr
  rw [PrimeGapNormality.Prime.eulerProd_coe_nat] at hm
  change Real.exp (-30) / Real.log (D Y : ℝ) ≤ varrho Y ∧
    varrho Y ≤ 1 / Real.log (D Y : ℝ) at hm
  have hlogD : 0 < Real.log (D Y : ℝ) := Real.log_pos (by linarith)
  have hsqrt := Real.sqrt_pos.2 hnu
  refine ⟨(div_le_div_of_nonneg_left (Real.exp_pos _).le hlogD (log_D_upper Y)).trans hm.1, ?_⟩
  exact hm.2.trans (by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (half_pos hsqrt) hloglo
    convert hh using 1 <;> ring)

theorem log_inv_varrho_nonneg (Y : ℕ) : 0 ≤ Real.log (1 / varrho Y) := by
  apply Real.log_nonneg
  exact (le_div_iff₀ (varrho_pos Y)).mpr (by simpa using varrho_le_one Y)

theorem log_inv_varrho_upper_eventually :
    ∀ᶠ Y in atTop, Real.log (1 / varrho Y) ≤ 30 + Real.log (nu Y) := by
  filter_upwards [varrho_bounds_eventually, nu_tendsto.eventually_ge_atTop 1]
    with Y hr hnu
  have hnu0 : 0 < nu Y := by linarith
  have hsqrt := Real.sqrt_pos.2 hnu0
  have hinv : 1 / varrho Y ≤ Real.exp 30 * Real.sqrt (nu Y) := by
    have hh := one_div_le_one_div_of_le (div_pos (Real.exp_pos _) hsqrt) hr.1
    calc
      _ ≤ 1 / (Real.exp (-30) / Real.sqrt (nu Y)) := hh
      _ = _ := by rw [Real.exp_neg]; field_simp
  have hlog := Real.log_le_log (one_div_pos.mpr (varrho_pos Y)) hinv
  rw [Real.log_mul (Real.exp_pos _).ne' hsqrt.ne', Real.log_exp] at hlog
  exact hlog.trans (by
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hnu)
    linarith [Real.log_le_log hsqrt hs])

theorem log_inv_varrho_div_nu_tendsto_zero :
    Tendsto (fun Y => Real.log (1 / varrho Y) / nu Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => 30 / nu Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nu_tendsto
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nu_tendsto
  have hu : Tendsto (fun Y => (30 + Real.log (nu Y)) / nu Y) atTop (𝓝 0) := by
    simpa only [add_div, Function.comp_apply, id_eq, zero_add] using hc.add hl
  apply squeeze_zero'
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (log_inv_varrho_nonneg Y) hnu
  · filter_upwards [log_inv_varrho_upper_eventually, nu_tendsto.eventually_ge_atTop 0]
      with Y hlog hnu
    exact div_le_div_of_nonneg_right hlog hnu
  · exact hu

theorem varrho_mul_L0_tendsto :
    Tendsto (fun Y => varrho Y * (L0 Y : ℝ)) atTop atTop := by
  have hlow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp nu_tendsto).const_mul_atTop
    (Real.exp_pos (-30))
  apply tendsto_atTop_mono' atTop _ hlow
  filter_upwards [varrho_bounds_eventually, nu_tendsto.eventually_gt_atTop 0] with Y hr hnu
  have hL : nu Y ^ (9 / 10 : ℝ) ≤ (L0 Y : ℝ) := Nat.le_ceil _
  have hh := mul_le_mul hr.1 hL (Real.rpow_nonneg hnu.le _) (varrho_pos Y).le
  have he : Real.exp (-30) / Real.sqrt (nu Y) * nu Y ^ (9 / 10 : ℝ) =
      Real.exp (-30) * nu Y ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = Real.exp (-30) * (nu Y ^ (9 / 10 : ℝ) / nu Y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hnu]; norm_num
  simpa only [Function.comp_apply, he] using hh

theorem varrho_mul_cellH_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => varrho Y * (cellH d Y : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ varrho_mul_L0_tendsto
  filter_upwards [L0_le_cellH_div_eight_eventually d] with Y hL
  apply mul_le_mul_of_nonneg_left _ (varrho_pos Y).le
  have hh : (0 : ℝ) ≤ cellH d Y := by positivity
  linarith

theorem inverse_reserve_scale_tendsto_zero {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => 1 / (varrho Y * (cellH d Y : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (varrho_mul_cellH_tendsto d)

theorem no_hit_scale_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y => Real.exp (-c * (varrho Y * (L0 Y : ℝ)))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (varrho_mul_L0_tendsto.const_mul_atTop hc)

#print axioms varrho_bounds_eventually
#print axioms log_inv_varrho_div_nu_tendsto_zero
#print axioms varrho_mul_L0_tendsto
#print axioms no_hit_scale_tendsto_zero

end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

import LambertDigits.Rates.ArithmeticWindows
import LambertDigits.Rates.MertensExplicit

/-! # Explicit roughness bounds for the optimized dilation cutoff -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

theorem varrho_le_one (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : varrho d Y ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    exact (PrimeGapNormality.Prime.one_sub_inv_pos (Nat.prime_of_mem_primesLE hp)).le
  · intro p hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith

theorem primeEulerProduct_eq_inv_varrho (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) :
    primeEulerProduct (D d Y) = (varrho d Y)⁻¹ := by
  simp only [primeEulerProduct, varrho, one_div, Finset.prod_inv_distrib]

theorem log_D_upper (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) :
    log (D d Y : ℝ) ≤ (nu d Y)^dilationExponent := by
  simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr (D_pos d Y))
    (optimizedDilation_le_exp d Y)

theorem log_D_lower_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (nu d Y)^dilationExponent / 2 ≤ log (D d Y : ℝ) := by
  filter_upwards [((tendsto_rpow_atTop dilationExponent_pos).comp (nu_tendsto d)).eventually_ge_atTop
    (2 * log 2)] with Y hν
  have hD : (1 : ℝ) ≤ D d Y := by exact_mod_cast D_pos d Y
  have hf := Nat.lt_floor_add_one (exp ((nu d Y)^dilationExponent))
  change exp ((nu d Y)^dilationExponent) < (D d Y : ℝ) + 1 at hf
  have hlog := log_le_log (exp_pos _) (show exp ((nu d Y)^dilationExponent) ≤
      2 * (D d Y : ℝ) by linarith)
  rw [log_exp, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlog
  change 2 * log 2 ≤ (nu d Y)^dilationExponent at hν
  linarith

/-- The lower constant `1/3` uses the table-free explicit Mertens bound. -/
theorem varrho_bounds_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y ∧
      varrho d Y ≤ 2 / (nu d Y)^dilationExponent := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (D_tendsto d))).eventually_ge_atTop 100,
    (D_tendsto d).eventually_ge_atTop 16, log_D_lower_eventually d]
      with Y hlog hD hlower
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hlogpos : 0 < log (D d Y : ℝ) := by linarith
  have hprod := primeEulerProduct_le_three_log hlog
  rw [primeEulerProduct_eq_inv_varrho] at hprod
  have hbig := hprod.trans (mul_le_mul_of_nonneg_left (log_D_upper d Y) (by norm_num : (0 : ℝ) ≤ 3))
  have hlo : 1 / (3 * (nu d Y)^dilationExponent) ≤ varrho d Y := by
    have hbig' : 1 / varrho d Y ≤ 3 * (nu d Y)^dilationExponent := by
      simpa only [one_div] using hbig
    have h := (div_le_iff₀ (varrho_pos d Y)).mp hbig'
    exact (div_le_iff₀ (by positivity : 0 < 3 * (nu d Y)^dilationExponent)).mpr (by nlinarith)
  have hm := (PrimeGapNormality.Prime.eulerProd_two_sided
    (show (16 : ℝ) ≤ D d Y by exact_mod_cast hD)).2
  rw [PrimeGapNormality.Prime.eulerProd_coe_nat] at hm
  change varrho d Y ≤ 1 / log (D d Y : ℝ) at hm
  refine ⟨hlo, hm.trans ?_⟩
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (half_pos hp) hlower
  convert h using 1 <;> ring

theorem log_inv_varrho_nonneg (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) :
    0 ≤ log (1 / varrho d Y) := by
  apply log_nonneg
  exact (le_div_iff₀ (varrho_pos d Y)).mpr (by simpa using varrho_le_one d Y)

theorem log_inv_varrho_upper_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, log (1 / varrho d Y) ≤ log 3 + log (nu d Y) := by
  filter_upwards [varrho_bounds_eventually d, (nu_tendsto d).eventually_ge_atTop 1]
    with Y hr hν
  have hn := activeNu_pos d (Y : ℝ)
  have hinv := one_div_le_one_div_of_le
    (by positivity : 0 < 1 / (3 * (nu d Y)^dilationExponent)) hr.1
  have hi : 1 / varrho d Y ≤ 3 * (nu d Y)^dilationExponent := by simpa using hinv
  have h := log_le_log (one_div_pos.mpr (varrho_pos d Y)) hi
  rw [log_mul (by norm_num : (3 : ℝ) ≠ 0) (rpow_pos_of_pos hn _).ne', log_rpow hn] at h
  have hl := log_nonneg hν
  have hb := dilationExponent_bounds.2
  change log (1 / varrho d Y) ≤ log 3 + dilationExponent * log (nu d Y) at h
  nlinarith

theorem log_inv_varrho_div_nu_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => log (1 / varrho d Y) / nu d Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => log 3 / nu d Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (nu_tendsto d)
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (nu_tendsto d)
  have hu : Tendsto (fun Y => (log 3 + log (nu d Y)) / nu d Y) atTop (𝓝 0) := by
    simpa only [add_div, Function.comp_apply, id_eq, zero_add] using hc.add hl
  apply squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun Y => div_nonneg (log_inv_varrho_nonneg d Y)
      (activeNu_pos d (Y : ℝ)).le
  · filter_upwards [log_inv_varrho_upper_eventually d] with Y h
    exact div_le_div_of_nonneg_right h (activeNu_pos d (Y : ℝ)).le

/-- The enlarged bottom band supplies a logarithmic expected number of hits. -/
theorem varrho_mul_L0_lower_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ Y in atTop, (K / 3) * log (nu d Y) ≤ varrho d Y * (L0 d K Y : ℝ) := by
  filter_upwards [varrho_bounds_eventually d, (nu_tendsto d).eventually_ge_atTop 1]
    with Y hr hν
  have hn := activeNu_pos d (Y : ℝ)
  have hp := rpow_pos_of_pos hn dilationExponent
  have hL : K * (nu d Y)^dilationExponent * log (nu d Y) ≤ (L0 d K Y : ℝ) := Nat.le_ceil _
  have h := mul_le_mul hr.1 hL
    (mul_nonneg (mul_nonneg hK hp.le) (log_nonneg hν)) (varrho_pos d Y).le
  calc
    _ = (1 / (3 * (nu d Y)^dilationExponent)) *
        (K * (nu d Y)^dilationExponent * log (nu d Y)) := by field_simp [hp.ne'] <;> ring
    _ ≤ _ := h

theorem varrho_mul_L0_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 < K) :
    Tendsto (fun Y => varrho d Y * (L0 d K Y : ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop (varrho_mul_L0_lower_eventually d hK.le)
    ((Real.tendsto_log_atTop.comp (nu_tendsto d)).const_mul_atTop (by positivity))

theorem varrho_mul_cellH_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => varrho d Y * (cellH d Y : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (varrho_mul_L0_tendsto d (K := 1) (by norm_num))
  filter_upwards [L0_le_cellH_div_eight_eventually d (K := 1) (by norm_num)] with Y hL
  apply mul_le_mul_of_nonneg_left _ (varrho_pos d Y).le
  have hh : (0 : ℝ) ≤ cellH d Y := by positivity
  linarith

theorem inverse_reserve_scale_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => 1 / (varrho d Y * (cellH d Y : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (varrho_mul_cellH_tendsto d)

theorem no_hit_scale_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    Tendsto (fun Y => exp (-c * (varrho d Y * (L0 d K Y : ℝ)))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((varrho_mul_L0_tendsto d hK).const_mul_atTop hc)

/-- A numerical choice of the bottom-band multiplier gives a quadratic
power saving for the literal no-hit term. -/
theorem no_hit_le_inv_sq_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hlarge : 6 ≤ c * K) :
    ∀ᶠ Y in atTop, exp (-c * (varrho d Y * (L0 d K Y : ℝ))) ≤ (nu d Y)^(-2 : ℝ) := by
  filter_upwards [varrho_mul_L0_lower_eventually d hK, (nu_tendsto d).eventually_ge_atTop 1]
    with Y hL hν
  rw [rpow_def_of_pos (activeNu_pos d (Y : ℝ))]
  apply exp_le_exp.mpr
  have hl := log_nonneg hν
  nlinarith

end LambertDigits.Rates.Arithmetic

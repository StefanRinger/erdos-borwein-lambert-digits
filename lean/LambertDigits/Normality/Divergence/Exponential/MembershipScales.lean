import LambertDigits.Normality.Divergence.Exponential.GainScales
import LambertDigits.Normality.Divergence.Exponential.PaperMembershipLoss

/-! Literal membership loss and its two actual coverage normalizations. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters

set_option backward.isDefEq.respectTransparency false

variable {a : ℕ} (d : MStarDataDiv a)

def memberOutBound (C : ℝ) (Y : ℕ) : ℝ :=
  2 / (D d Y : ℝ) + (10 * nu d Y + C) / (L0 d Y : ℝ)^2

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem D_ge_half_exp_sqrt_eventually :
    ∀ᶠ Y in atTop, Real.exp (Real.sqrt (nu d Y)) / 2 ≤ (D d Y : ℝ) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (nu_tendsto d))).eventually_ge_atTop 2] with Y hexp
  simp only [Function.comp_apply] at hexp
  have hf := Nat.lt_floor_add_one (Real.exp (Real.sqrt (d.activeNu (Y : ℝ))))
  change Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) < (D d Y : ℝ) + 1 at hf
  rw [← nu_eq d Y] at hf
  linarith

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem nu_rpow_div_D_tendsto_zero (s : ℝ) :
    Tendsto (fun Y => nu d Y ^ s / (D d Y : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun Y => nu d Y ^ s / Real.exp (Real.sqrt (nu d Y))) atTop (𝓝 0) := by
    apply ((isLittleO_rpow_exp_atTop (2 * s)).tendsto_div_nhds_zero.comp
      (Real.tendsto_sqrt_atTop.comp (nu_tendsto d))).congr'
    filter_upwards [(nu_tendsto d).eventually_gt_atTop 0] with Y hnu
    have he : (Real.sqrt (nu d Y)) ^ (2 * s) = nu d Y ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnu.le]
      congr 1
      ring
    simpa only [Function.comp_apply, he]
  have hu : Tendsto (fun Y => 2 * (nu d Y ^ s / Real.exp (Real.sqrt (nu d Y)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 2
  apply squeeze_zero' (g := fun Y => 2 * (nu d Y ^ s / Real.exp (Real.sqrt (nu d Y))))
  · filter_upwards [(nu_tendsto d).eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (Real.rpow_nonneg hnu _) (Nat.cast_nonneg _)
  · filter_upwards [D_ge_half_exp_sqrt_eventually d, (nu_tendsto d).eventually_ge_atTop 0]
      with Y hD hnu
    calc
      _ ≤ nu d Y ^ s / (Real.exp (Real.sqrt (nu d Y)) / 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hnu _) (by positivity) hD
      _ = _ := by ring
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem variance_part_le_eventually (C : ℝ) :
    ∀ᶠ Y in atTop, (10 * nu d Y + C) / (L0 d Y : ℝ)^2 ≤ 11 * nu d Y ^ (-4 / 5 : ℝ) := by
  filter_upwards [(nu_tendsto d).eventually_ge_atTop C, (nu_tendsto d).eventually_ge_atTop 1]
    with Y hC hnu
  have hnu0 : 0 < nu d Y := by linarith
  have hL := Nat.le_ceil (nu d Y ^ (9 / 10 : ℝ))
  have hpow : nu d Y ^ (9 / 5 : ℝ) ≤ (L0 d Y : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hnu0.le _) hL 2
    have he : (nu d Y ^ (9 / 10 : ℝ))^2 = nu d Y ^ (9 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnu0.le]
      norm_num
    simpa only [he, L0] using hh
  calc
    _ ≤ (11 * nu d Y) / (L0 d Y : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (11 * nu d Y) / nu d Y ^ (9 / 5 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnu0 _) hpow
    _ = 11 * (nu d Y ^ (1 : ℝ) / nu d Y ^ (9 / 5 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_sub hnu0]; norm_num

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBound_nonneg_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y in atTop, 0 ≤ memberOutBound d C Y := by
  filter_upwards [(nu_tendsto d).eventually_ge_atTop 0] with Y hnu
  unfold memberOutBound
  positivity

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBound_le_eventually (C : ℝ) :
    ∀ᶠ Y in atTop, memberOutBound d C Y ≤ 2 / (D d Y : ℝ) + 11 * nu d Y ^ (-4 / 5 : ℝ) := by
  filter_upwards [variance_part_le_eventually d C] with Y hv
  exact add_le_add le_rfl hv

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBound_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (memberOutBound d C) atTop (𝓝 0) := by
  have hD : Tendsto (fun Y => 2 / (D d Y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (D_tendsto d))
  have hv : Tendsto (fun Y => 11 * nu d Y ^ (-4 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp (nu_tendsto d)).const_mul 11
  exact squeeze_zero' (memberOutBound_nonneg_eventually d hC) (memberOutBound_le_eventually d C)
    (by simpa only [add_zero] using hD.add hv)

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem inverse_varrho_upper_eventually :
    ∀ᶠ Y in atTop, 1 / varrho d Y ≤ Real.exp 30 * Real.sqrt (nu d Y) := by
  filter_upwards [varrho_bounds_eventually d, (nu_tendsto d).eventually_gt_atTop 0]
    with Y hr hnu
  have hh := one_div_le_one_div_of_le
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hnu)) hr.1
  calc
    _ ≤ 1 / (Real.exp (-30) / Real.sqrt (nu d Y)) := hh
    _ = _ := by rw [Real.exp_neg]; field_simp

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBound_div_varrho_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => memberOutBound d C Y / varrho d Y) atTop (𝓝 0) := by
  have hfirst := (nu_rpow_div_D_tendsto_zero d (1 / 2)).const_mul (2 * Real.exp 30)
  have hsecond := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
    (nu_tendsto d)).const_mul (11 * Real.exp 30)
  have hu : Tendsto (fun Y => (2 * Real.exp 30) * (nu d Y ^ (1 / 2 : ℝ) / D d Y) +
      (11 * Real.exp 30) * nu d Y ^ (-3 / 10 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, Function.comp_def, neg_div] using hfirst.add hsecond
  apply squeeze_zero' (g := fun Y => (2 * Real.exp 30) * (nu d Y ^ (1 / 2 : ℝ) / D d Y) +
      (11 * Real.exp 30) * nu d Y ^ (-3 / 10 : ℝ))
  · filter_upwards [memberOutBound_nonneg_eventually d hC] with Y hY
    exact div_nonneg hY (varrho_pos d Y).le
  · filter_upwards [memberOutBound_le_eventually d C, inverse_varrho_upper_eventually d,
      (nu_tendsto d).eventually_gt_atTop 0] with Y hp hr hnu
    have hmul := mul_le_mul hp hr (one_div_pos.mpr (varrho_pos d Y)).le
      (by positivity : 0 ≤ 2 / (D d Y : ℝ) + 11 * nu d Y ^ (-4 / 5 : ℝ))
    have he : nu d Y ^ (-4 / 5 : ℝ) * Real.sqrt (nu d Y) = nu d Y ^ (-3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnu]
      norm_num
    calc
      _ = memberOutBound d C Y * (1 / varrho d Y) := by ring
      _ ≤ _ := hmul
      _ = (2 * Real.exp 30) * (Real.sqrt (nu d Y) / D d Y) +
          (11 * Real.exp 30) * (nu d Y ^ (-4 / 5 : ℝ) * Real.sqrt (nu d Y)) := by ring
      _ = _ := by rw [he, Real.sqrt_eq_rpow]
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBound_varrho_blockStep_tendsto_zero {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) :
    Tendsto (fun Y => memberOutBound d C Y * varrho d Y * (blockStep d κ Y : ℝ))
      atTop (𝓝 0) := by
  let A := 1 / (2 * κ * Real.log a) + 1
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hfirst : Tendsto (fun Y => (2 * A) * (nu d Y / D d Y)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using (nu_rpow_div_D_tendsto_zero d 1).const_mul (2 * A)
  have hsecond : Tendsto (fun Y => (22 * A) * nu d Y ^ (-3 / 10 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp (nu_tendsto d)).const_mul (22 * A)
  have hu : Tendsto (fun Y => (2 * A) * (nu d Y / D d Y) + (22 * A) * nu d Y ^ (-3 / 10 : ℝ))
      atTop (𝓝 0) := by simpa only [add_zero] using hfirst.add hsecond
  apply squeeze_zero' (g := fun Y => (2 * A) * (nu d Y / D d Y) + (22 * A) * nu d Y ^ (-3 / 10 : ℝ))
  · filter_upwards [memberOutBound_nonneg_eventually d hC] with Y hY
    exact mul_nonneg (mul_nonneg hY (varrho_pos d Y).le) (Nat.cast_nonneg _)
  · filter_upwards [variance_part_le_eventually d C, varrho_bounds_eventually d,
      blockStep_le_const_nu_eventually d hκ, (nu_tendsto d).eventually_gt_atTop 0]
      with Y hv hr hs hnu
    have hfst := mul_le_mul
      (mul_le_mul_of_nonneg_left (varrho_le_one d Y) (by positivity : 0 ≤ 2 / (D d Y : ℝ)))
      hs (Nat.cast_nonneg _) (by positivity : 0 ≤ (2 / (D d Y : ℝ)) * 1)
    have hsnd := mul_le_mul (mul_le_mul hv hr.2 (varrho_pos d Y).le
      (by positivity : 0 ≤ 11 * nu d Y ^ (-4 / 5 : ℝ))) hs (Nat.cast_nonneg _)
      (by positivity : 0 ≤ (11 * nu d Y ^ (-4 / 5 : ℝ)) * (2 / Real.sqrt (nu d Y)))
    have he : nu d Y ^ (-4 / 5 : ℝ) / Real.sqrt (nu d Y) * nu d Y = nu d Y ^ (-3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = nu d Y ^ ((-4 / 5 : ℝ) - 1 / 2) * nu d Y ^ (1 : ℝ) := by
          rw [Real.rpow_sub hnu, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hnu]; norm_num
    have hfst' : (2 / (D d Y : ℝ)) * varrho d Y * (blockStep d κ Y : ℝ) ≤
        (2 * A) * (nu d Y / D d Y) := by
      calc
        _ ≤ ((2 / (D d Y : ℝ)) * 1) * (A * nu d Y) := hfst
        _ = _ := by ring
    have hsnd' : ((10 * nu d Y + C) / (L0 d Y : ℝ)^2) * varrho d Y * (blockStep d κ Y : ℝ) ≤
        (22 * A) * nu d Y ^ (-3 / 10 : ℝ) := by
      apply hsnd.trans_eq
      change (11 * nu d Y ^ (-4 / 5 : ℝ)) * (2 / Real.sqrt (nu d Y)) * (A * nu d Y) = _
      calc
        _ = (22 * A) * (nu d Y ^ (-4 / 5 : ℝ) / Real.sqrt (nu d Y) * nu d Y) := by ring
        _ = _ := by rw [he]
    unfold memberOutBound
    nlinarith [hfst', hsnd']
  · exact hu

#print axioms nu_rpow_div_D_tendsto_zero
#print axioms memberOutBound_tendsto_zero
#print axioms memberOutBound_div_varrho_tendsto_zero
#print axioms memberOutBound_varrho_blockStep_tendsto_zero

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters

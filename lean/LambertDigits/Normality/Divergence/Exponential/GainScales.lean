import LambertDigits.Normality.Divergence.Exponential.GainFoundations

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters
set_option backward.isDefEq.respectTransparency false

def gapArgument {a : ℕ} (d : MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ :=
  Real.log (1 / atomDelta d κ Y) / Real.log a
def gapRoundingError {a : ℕ} (d : MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ :=
  (⌈gapArgument d κ Y⌉₊ : ℝ) - gapArgument d κ Y
/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem gapArgument_eq {a : ℕ} (d : MStarDataDiv a) (κ : ℝ) {Y : ℕ}
    (hH : 0 < cellH d Y) :
    gapArgument d κ Y = logCellH d Y / (2 * κ * Real.log a) := by
  unfold gapArgument atomDelta cellWidth logCellH
  rw [one_div, Real.log_inv, Real.log_rpow (Nat.cast_pos.mpr hH)]
  ring

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem gapRoundingError_bounds_eventually {a : ℕ} (d : MStarDataDiv a) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, 0 ≤ gapRoundingError d κ Y ∧ gapRoundingError d κ Y ≤ 1 := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1] with Y hH
  have harg : 0 ≤ gapArgument d κ Y := by
    rw [gapArgument_eq d κ (by omega)]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)
  have hceil := Nat.le_ceil (gapArgument d κ Y)
  have hceil' := Nat.ceil_lt_add_one harg
  unfold gapRoundingError
  constructor <;> linarith

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem gapRoundingError_div_logCellH_tendsto_zero {a : ℕ} (d : MStarDataDiv a)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => gapRoundingError d κ Y / logCellH d Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 1 / logCellH d Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (logCellH_tendsto d)
  apply squeeze_zero'
  · filter_upwards [gapRoundingError_bounds_eventually d hκ,
      (logCellH_tendsto d).eventually_ge_atTop 0] with Y he hh
    exact div_nonneg he.1 hh
  · filter_upwards [gapRoundingError_bounds_eventually d hκ,
      (logCellH_tendsto d).eventually_ge_atTop 0] with Y he hh
    exact div_le_div_of_nonneg_right he.2 hh
  · exact hu

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem blockStep_div_logCellH_tendsto {a : ℕ} (d : MStarDataDiv a) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => (blockStep d κ Y : ℝ) / logCellH d Y) atTop
      (𝓝 (1 / (2 * κ * Real.log a))) := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hlog := Real.log_pos ha
  have hh := ((gapRoundingError_div_logCellH_tendsto_zero d hκ).add
    ((L0_div_logCellH_tendsto_zero d).const_mul 4)).add_const (1 / (2 * κ * Real.log a))
  simp only [mul_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
    (logCellH_tendsto d).eventually_gt_atTop 0] with Y hH hh
  change gapRoundingError d κ Y / logCellH d Y + 4 * ((L0 d Y : ℝ) / logCellH d Y) +
      1 / (2 * κ * Real.log a) = (blockStep d κ Y : ℝ) / logCellH d Y
  simp only [blockStep, atomK, atomGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change gapRoundingError d κ Y / logCellH d Y + 4 * ((L0 d Y : ℝ) / logCellH d Y) +
      1 / (2 * κ * Real.log a) =
    ((⌈gapArgument d κ Y⌉₊ : ℝ) + 3 * (L0 d Y : ℝ) + (L0 d Y : ℝ)) / logCellH d Y
  unfold gapRoundingError
  rw [gapArgument_eq d κ hH]
  field_simp [hh.ne', hκ.ne', hlog.ne'] <;> ring

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem atomTheta_pos {a : ℕ} (d : MStarDataDiv a) (κ : ℝ) {C : ℝ} (hC : 0 < C)
    {Y : ℕ} (hH : 0 < cellH d Y) : 0 < atomTheta d κ C Y :=
  div_pos (mul_pos hC (cellWidth_pos (κ := κ) hH)) (varrho_pos d Y)

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem log_inv_atomTheta {a : ℕ} (d : MStarDataDiv a) (κ : ℝ) {C : ℝ} (hC : 0 < C)
    {Y : ℕ} (hH : 0 < cellH d Y) :
    Real.log (1 / atomTheta d κ C Y) =
      (1 / (2 * κ)) * logCellH d Y - Real.log C - Real.log (1 / varrho d Y) := by
  have hδ : 0 < atomDelta d κ Y := cellWidth_pos (κ := κ) hH
  unfold atomTheta
  rw [one_div, Real.log_inv, Real.log_div (mul_pos hC hδ).ne' (varrho_pos d Y).ne',
    Real.log_mul hC.ne' hδ.ne']
  unfold atomDelta cellWidth logCellH
  rw [Real.log_rpow (Nat.cast_pos.mpr hH)]
  simp only [one_div, Real.log_inv]
  ring

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem log_inv_atomTheta_div_logCellH_tendsto {a : ℕ} (d : MStarDataDiv a)
    (κ : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun Y => Real.log (1 / atomTheta d κ C Y) / logCellH d Y)
      atTop (𝓝 (1 / (2 * κ))) := by
  have hc : Tendsto (fun Y => Real.log C / logCellH d Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (logCellH_tendsto d)
  have hh : Tendsto (fun Y => (1 / (2 * κ)) - Real.log C / logCellH d Y -
      Real.log (1 / varrho d Y) / logCellH d Y) atTop (𝓝 (1 / (2 * κ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hc).sub
      (log_inv_varrho_div_logCellH_tendsto_zero d)
  apply hh.congr'
  filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0,
    (logCellH_tendsto d).eventually_gt_atTop 0] with Y hH hh
  rw [log_inv_atomTheta d κ hC hH]
  field_simp [hh.ne'] <;> ring

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem log_inv_atomTheta_tendsto {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y => Real.log (1 / atomTheta d κ C Y)) atTop atTop := by
  have hs : 0 < 1 / (2 * κ) := by positivity
  have hratio := (log_inv_atomTheta_div_logCellH_tendsto d κ hC).eventually
    (le_mem_nhds (show (1 / (2 * κ)) / 2 < 1 / (2 * κ) by linarith))
  have hlow : ∀ᶠ Y in atTop,
      ((1 / (2 * κ)) / 2) * logCellH d Y ≤ Real.log (1 / atomTheta d κ C Y) := by
    filter_upwards [hratio, (logCellH_tendsto d).eventually_gt_atTop 0] with Y hr hh
    exact (le_div_iff₀ hh).mp hr
  exact tendsto_atTop_mono' atTop hlow ((logCellH_tendsto d).const_mul_atTop (half_pos hs))

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem atomTheta_tendsto_zero {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (atomTheta d κ C) atTop (𝓝 0) := by
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp (log_inv_atomTheta_tendsto d hκ hC)).congr'
  filter_upwards [(cellH_tendsto d).eventually_gt_atTop 0] with Y hH
  simp only [Function.comp_apply, one_div, Real.log_inv, neg_neg,
    Real.exp_log (atomTheta_pos d κ hC hH)]

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem atomTheta_between_zero_one_eventually {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ Y in atTop, 0 < atomTheta d κ C Y ∧ atomTheta d κ C Y < 1 := by
  filter_upwards [(atomTheta_tendsto_zero d hκ hC).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    (cellH_tendsto d).eventually_gt_atTop 0] with Y ht hH
  exact ⟨atomTheta_pos d κ hC hH, ht⟩

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem gain_ratio_tendsto_one {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y => Real.log (1 / atomTheta d κ C Y) /
      ((blockStep d κ Y : ℝ) * Real.log a)) atTop (𝓝 1) := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hlog := Real.log_pos ha
  have hd : Tendsto (fun Y => ((blockStep d κ Y : ℝ) * Real.log a) / logCellH d Y)
      atTop (𝓝 (1 / (2 * κ))) := by
    have hh := (blockStep_div_logCellH_tendsto d hκ).mul_const (Real.log a)
    convert hh using 1
    · funext Y; ring
    · field_simp
  have hs : 1 / (2 * κ) ≠ 0 := by positivity
  have hh := (log_inv_atomTheta_div_logCellH_tendsto d κ hC).div hd hs
  simp only [div_self hs] at hh
  apply hh.congr'
  filter_upwards [(logCellH_tendsto d).eventually_gt_atTop 0,
    (L0_tendsto d).eventually_gt_atTop 0] with Y hH hL
  have hstep : (0 : ℝ) < blockStep d κ Y := by
    apply Nat.cast_pos.mpr
    unfold blockStep
    omega
  change (Real.log (1 / atomTheta d κ C Y) / logCellH d Y) /
      (((blockStep d κ Y : ℝ) * Real.log a) / logCellH d Y) =
    Real.log (1 / atomTheta d κ C Y) / ((blockStep d κ Y : ℝ) * Real.log a)
  field_simp [hH.ne', hstep.ne', hlog.ne']

/-- Paper: X:gain, literal active information gain including all roundings.
-/
theorem blockStep_le_const_nu_eventually {a : ℕ} (d : MStarDataDiv a) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, (blockStep d κ Y : ℝ) ≤
      (1 / (2 * κ * Real.log a) + 1) * nu d Y := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hc : 0 ≤ 1 / (2 * κ * Real.log a) + 1 := by positivity
  filter_upwards [(blockStep_div_logCellH_tendsto d hκ).eventually_le_const
      (show 1 / (2 * κ * Real.log a) < 1 / (2 * κ * Real.log a) + 1 by linarith),
    (logCellH_tendsto d).eventually_gt_atTop 0, logCellH_upper_eventually d]
    with Y hratio hh hupper
  exact ((div_le_iff₀ hh).mp hratio).trans (mul_le_mul_of_nonneg_left hupper hc)

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters

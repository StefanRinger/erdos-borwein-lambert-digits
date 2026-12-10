import LambertDigits.Rates.CellRoughness

/-! # Quantitative gain of the actual optimized card selection

Every rounding term is retained. The final bound has the corrected
budget weight, including its logarithmic factor.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

def gainGapArgument (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ :=
  log (1 / atomDelta d κ Y) / log a

def gainGapError (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ :=
  (⌈gainGapArgument d κ Y⌉₊ : ℝ) - gainGapArgument d κ Y

theorem gainGapArgument_eq (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ)
    {Y : ℕ} (hH : 0 < cellH d Y) :
    gainGapArgument d κ Y = logCellH d Y / (2 * κ * log a) := by
  unfold gainGapArgument atomDelta cellWidth logCellH
  rw [one_div, log_inv, log_rpow (Nat.cast_pos.mpr hH)]
  ring

theorem gainGapError_bounds (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {κ : ℝ}
    (hκ : 0 < κ) {Y : ℕ} (hH : 1 ≤ cellH d Y) :
    0 ≤ gainGapError d κ Y ∧ gainGapError d κ Y ≤ 1 := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have harg : 0 ≤ gainGapArgument d κ Y := by
    rw [gainGapArgument_eq d κ (by omega)]
    exact div_nonneg (log_nonneg (by exact_mod_cast hH)) (by positivity)
  have hceil := Nat.le_ceil (gainGapArgument d κ Y)
  have hceil' := Nat.ceil_lt_add_one harg
  unfold gainGapError
  constructor <;> linarith

theorem blockStep_exact (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (K κ : ℝ) (Y : ℕ) :
    (blockStep d K κ Y : ℝ) = gainGapArgument d κ Y + gainGapError d κ Y +
      4 * (L0 d K Y : ℝ) := by
  simp only [blockStep, atomK, atomGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change (⌈gainGapArgument d κ Y⌉₊ : ℝ) + 3 * (L0 d K Y : ℝ) + (L0 d K Y : ℝ) = _
  unfold gainGapError
  ring

theorem atomTheta_positive (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ)
    {C : ℝ} (hC : 0 < C) {Y : ℕ} (hH : 0 < cellH d Y) :
    0 < atomTheta d κ C Y :=
  div_pos (mul_pos hC (cellWidth_pos hH)) (varrho_pos d Y)

theorem log_inv_atomTheta_exact (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ)
    {C : ℝ} (hC : 0 < C) {Y : ℕ} (hH : 0 < cellH d Y) :
    log (1 / atomTheta d κ C Y) =
      logCellH d Y / (2 * κ) - log C - log (1 / varrho d Y) := by
  have hδ : 0 < atomDelta d κ Y := cellWidth_pos hH
  unfold atomTheta
  rw [one_div, log_inv, log_div (mul_pos hC hδ).ne' (varrho_pos d Y).ne',
    log_mul hC.ne' hδ.ne']
  unfold atomDelta cellWidth logCellH
  rw [log_rpow (Nat.cast_pos.mpr hH)]
  simp only [one_div, log_inv]
  ring

private theorem inverse_le_budget {ν : ℝ} (hν : exp 1 ≤ ν) :
    1 / ν ≤ budgetWeight ν ∧ log ν / ν ≤ budgetWeight ν := by
  have hν1 : 1 ≤ ν := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hl : 1 ≤ log ν := by simpa only [log_exp] using log_le_log (exp_pos (1 : ℝ)) hν
  have hβ : budgetExponent ≤ 1 := by rw [budgetExponent_eq_one_sub]; linarith [dilationExponent_pos]
  have hp : 1 / ν ≤ ν ^ (-budgetExponent) := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hν1 (by linarith)
  constructor
  · exact hp.trans (le_mul_of_one_le_right (by positivity) hl)
  · simpa only [budgetWeight, div_eq_mul_inv, mul_comm, one_mul, mul_one] using
      mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ log ν)

theorem L0_div_nu_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {K : ℝ}
    (hK : 0 ≤ K) :
    ∀ᶠ Y in atTop, (L0 d K Y : ℝ) / nu d Y ≤ (K + 1) * budgetWeight (nu d Y) := by
  filter_upwards [(nu_tendsto d).eventually_ge_atTop (exp 1)] with Y hν
  have hn := activeNu_pos d (Y : ℝ)
  have hν1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hbase : 0 ≤ K * (nu d Y)^dilationExponent * log (nu d Y) := by
    exact mul_nonneg (mul_nonneg hK (rpow_nonneg hn.le _)) (log_nonneg hν1)
  have hc : (L0 d K Y : ℝ) ≤ K * (nu d Y)^dilationExponent * log (nu d Y) + 1 :=
    (Nat.ceil_lt_add_one hbase).le
  have hd := div_le_div_of_nonneg_right hc hn.le
  rw [add_div, L0_base_div_nu] at hd
  nlinarith [(inverse_le_budget hν).1]

/-- Explicit coefficient of the error in the actual retained gain. -/
def gainErrorConstant (a : ℕ) (K κ C : ℝ) : ℝ :=
  8 * κ * ((4 * K + 5) * log a + |log C| + log 3 + 1)

theorem gainErrorConstant_pos (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ C : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) : 0 < gainErrorConstant a K κ C := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  unfold gainErrorConstant
  positivity

/-- The actual denominator has its full logarithmic size. -/
theorem gain_denominator_lower_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, nu d Y / (8 * κ) ≤ (blockStep d K κ Y : ℝ) * log a := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1,
    logCellH_lower_eventually d] with Y hH hh
  have he := (gainGapError_bounds d hκ hH).1
  have hg : gainGapArgument d κ Y * log a = logCellH d Y / (2 * κ) := by
    rw [gainGapArgument_eq d κ (by omega)]
    field_simp
    <;> ring
  have hs := blockStep_exact d K κ Y
  have hlo : logCellH d Y / (2 * κ) ≤ (blockStep d K κ Y : ℝ) * log a := by
    rw [hs]
    have hL : (0 : ℝ) ≤ L0 d K Y := by positivity
    nlinarith
  have hdiv : nu d Y / (8 * κ) ≤ logCellH d Y / (2 * κ) := by
    have h := div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 2 * κ)
    convert h using 1 <;> ring
  exact hdiv.trans hlo

/-- The rounded gain differs from one by the budget weight, with a fully explicit coefficient. -/
theorem gain_ratio_error_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ C : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ Y in atTop,
      |1 - log (1 / atomTheta d κ C Y) / ((blockStep d K κ Y : ℝ) * log a)| ≤
        gainErrorConstant a K κ C * budgetWeight (nu d Y) := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1,
    gain_denominator_lower_eventually d K hκ, L0_div_nu_budget d hK,
    log_inv_varrho_upper_eventually d, (nu_tendsto d).eventually_ge_atTop (exp 1)]
    with Y hH hden hL hρ hν
  let ν := nu d Y
  let W := budgetWeight ν
  let D := (blockStep d K κ Y : ℝ) * log a
  let T := log (1 / atomTheta d κ C Y)
  have hn : 0 < ν := activeNu_pos d (Y : ℝ)
  have hden0 : 0 < D := (div_pos hn (by positivity)).trans_le hden
  have hi := inverse_le_budget hν
  have he := gainGapError_bounds d hκ hH
  have hW : 0 ≤ W := budgetWeight_nonneg
    ((one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν)
  have hmain : gainGapArgument d κ Y * log a = logCellH d Y / (2 * κ) := by
    rw [gainGapArgument_eq d κ (by omega)]
    field_simp
    <;> ring
  have hdiff : D - T = (gainGapError d κ Y + 4 * (L0 d K Y : ℝ)) * log a +
      log C + log (1 / varrho d Y) := by
    dsimp only [D, T]
    rw [blockStep_exact d K κ Y, log_inv_atomTheta_exact d κ hC (by omega)]
    nlinarith
  have habs : |D - T| ≤ (1 + 4 * (L0 d K Y : ℝ)) * log a + |log C| +
      log 3 + log ν := by
    rw [hdiff]
    have hp : 0 ≤ (gainGapError d κ Y + 4 * (L0 d K Y : ℝ)) * log a :=
      mul_nonneg (add_nonneg he.1 (by positivity)) hla.le
    have hρ0 := log_inv_varrho_nonneg d Y
    have hh := (abs_add_le ((gainGapError d κ Y + 4 * (L0 d K Y : ℝ)) * log a + log C)
      (log (1 / varrho d Y))).trans
      (add_le_add (abs_add_le ((gainGapError d κ Y + 4 * (L0 d K Y : ℝ)) * log a) (log C)) le_rfl)
    rw [abs_of_nonneg hp, abs_of_nonneg hρ0] at hh
    dsimp only [ν]
    nlinarith
  have hnorm : |D - T| / ν ≤
      ((4 * K + 5) * log a + |log C| + log 3 + 1) * W := by
    apply (div_le_div_of_nonneg_right habs hn.le).trans
    have hid : 1 / ν ≤ W := hi.1
    have hlogd : log ν / ν ≤ W := hi.2
    have hLd : (L0 d K Y : ℝ) / ν ≤ (K + 1) * W := hL
    have hc0 : 0 ≤ |log C| := abs_nonneg _
    have h3 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hid hla.le
    have h2 := mul_le_mul_of_nonneg_right hLd (by positivity : 0 ≤ 4 * log a)
    have h3' := mul_le_mul_of_nonneg_right hid hc0
    have h4 := mul_le_mul_of_nonneg_right hid h3
    calc
      _ = (1 / ν) * log a + ((L0 d K Y : ℝ) / ν) * (4 * log a) +
          (1 / ν) * |log C| + (1 / ν) * log 3 + log ν / ν := by ring
      _ ≤ _ := by nlinarith
  have hratio : |1 - T / D| = |D - T| / D := by
    rw [one_sub_div hden0.ne', abs_div, abs_of_pos hden0]
  change |1 - T / D| ≤ _
  rw [hratio]
  calc
    _ ≤ |D - T| / (ν / (8 * κ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ = 8 * κ * (|D - T| / ν) := by field_simp <;> ring
    _ ≤ 8 * κ * (((4 * K + 5) * log a + |log C| + log 3 + 1) * W) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by unfold gainErrorConstant; ring

/-- A fixed linear bound for the full selected step. -/
theorem blockStep_le_const_nu_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, (blockStep d K κ Y : ℝ) ≤
      (1 / (2 * κ * log a) + 4 * K + 5) * nu d Y := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1,
    logCellH_upper_eventually d, L0_div_nu_budget d hK,
    (budgetWeight_tendsto_zero.comp (nu_tendsto d)).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (nu_tendsto d).eventually_ge_atTop 1] with Y hH hh hL hW hν
  have hn := activeNu_pos d (Y : ℝ)
  have hL' : (L0 d K Y : ℝ) ≤ (K + 1) * nu d Y := by
    change budgetWeight (nu d Y) ≤ 1 at hW
    have hsmall : (L0 d K Y : ℝ) / nu d Y ≤ K + 1 :=
      hL.trans (by nlinarith)
    exact (div_le_iff₀ hn).mp hsmall
  have he := (gainGapError_bounds d hκ hH).2
  have hg : gainGapArgument d κ Y ≤ nu d Y / (2 * κ * log a) := by
    rw [gainGapArgument_eq d κ (by omega)]
    exact div_le_div_of_nonneg_right hh (by positivity)
  rw [blockStep_exact]
  calc
    _ ≤ nu d Y / (2 * κ * log a) + nu d Y + 4 * ((K + 1) * nu d Y) := by nlinarith
    _ = _ := by ring

/-- The actual local atom budget eventually lies strictly between zero and one. -/
theorem atomTheta_between_zero_one_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ C : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ Y in atTop, 0 < atomTheta d κ C Y ∧ atomTheta d κ C Y < 1 := by
  have hlim : Tendsto (fun Y => gainErrorConstant a K κ C * budgetWeight (nu d Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul (gainErrorConstant a K κ C)
  filter_upwards [gain_ratio_error_eventually d hK hκ hC,
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    gain_denominator_lower_eventually d K hκ,
    (cellH_tendsto d).eventually_gt_atTop 0] with Y hg hsmall hd hH
  have hθ := atomTheta_positive d κ hC hH
  have hd0 : 0 < (blockStep d K κ Y : ℝ) * log a :=
    (div_pos (activeNu_pos d (Y : ℝ)) (by positivity)).trans_le hd
  have hr : (1 / 2 : ℝ) ≤ log (1 / atomTheta d κ C Y) /
      ((blockStep d K κ Y : ℝ) * log a) := by
    have h := (abs_le.mp (hg.trans hsmall)).2
    linarith
  have hlog : 0 < log (1 / atomTheta d κ C Y) :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hd0).trans_le ((le_div_iff₀ hd0).mp hr)
  have hi : 1 < 1 / atomTheta d κ C Y :=
    (log_pos_iff (one_div_pos.mpr hθ).le).mp hlog
  exact ⟨hθ, by have h := (lt_div_iff₀ hθ).mp hi; simpa only [one_mul] using h⟩

#print axioms gain_ratio_error_eventually
#print axioms blockStep_le_const_nu_eventually
#print axioms atomTheta_between_zero_one_eventually
end LambertDigits.Rates.Arithmetic

import LambertDigits.Rates.Effective.CoverageScalars

/-! # Finite gain bounds at an explicit logarithmic mass

`thm:rate`. The rounding identities are
used, with every numerical prerequisite exposed at one scale.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

theorem inverse_le_budget_at {ν : ℝ} (hν : exp 1 ≤ ν) :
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

theorem L0_div_nu_budget_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {K : ℝ}
    (hK : 0 ≤ K) (Y : ℕ) (hν : exp 1 ≤ nu d Y) :
    (L0 d K Y : ℝ) / nu d Y ≤ (K + 1) * budgetWeight (nu d Y) := by
  have hn := activeNu_pos d (Y : ℝ)
  have hν1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hbase : 0 ≤ K * (nu d Y)^dilationExponent * log (nu d Y) := by
    exact mul_nonneg (mul_nonneg hK (rpow_nonneg hn.le _)) (log_nonneg hν1)
  have hc : (L0 d K Y : ℝ) ≤ K * (nu d Y)^dilationExponent * log (nu d Y) + 1 :=
    (Nat.ceil_lt_add_one hbase).le
  have hd := div_le_div_of_nonneg_right hc hn.le
  rw [add_div, L0_base_div_nu] at hd
  nlinarith [(inverse_le_budget_at hν).1]

theorem gain_denominator_lower_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (K : ℝ) {κ : ℝ} (hκ : 0 < κ) (Y : ℕ)
    (hH : 1 ≤ cellH d Y) (hh : nu d Y / 4 ≤ logCellH d Y) :
    nu d Y / (8 * κ) ≤ (blockStep d K κ Y : ℝ) * log a := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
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

theorem gain_ratio_error_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ C : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hC : 0 < C) (Y : ℕ)
    (hH : 1 ≤ cellH d Y) (hh : nu d Y / 4 ≤ logCellH d Y)
    (hρ : log (1 / varrho d Y) ≤ log 3 + log (nu d Y))
    (hν : exp 1 ≤ nu d Y) :
   
      |1 - log (1 / atomTheta d κ C Y) / ((blockStep d K κ Y : ℝ) * log a)| ≤
        gainErrorConstant a K κ C * budgetWeight (nu d Y) := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
  have hden := gain_denominator_lower_at d K hκ Y hH hh
  have hL := L0_div_nu_budget_at d hK Y hν
  let ν := nu d Y
  let W := budgetWeight ν
  let D := (blockStep d K κ Y : ℝ) * log a
  let T := log (1 / atomTheta d κ C Y)
  have hn : 0 < ν := activeNu_pos d (Y : ℝ)
  have hden0 : 0 < D := (div_pos hn (by positivity)).trans_le hden
  have hi := inverse_le_budget_at hν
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

theorem blockStep_le_const_nu_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (Y : ℕ)
    (hH : 1 ≤ cellH d Y) (hh : logCellH d Y ≤ nu d Y)
    (hνe : exp 1 ≤ nu d Y) (hW : budgetWeight (nu d Y) ≤ 1) :
    (blockStep d K κ Y : ℝ) ≤
      (1 / (2 * κ * log a) + 4 * K + 5) * nu d Y := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hla := log_pos ha
  have hν : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
  have hL := L0_div_nu_budget_at d hK Y hνe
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

theorem atomTheta_between_zero_one_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K κ C : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hC : 0 < C) (Y : ℕ)
    (hH : 1 ≤ cellH d Y) (hh : nu d Y / 4 ≤ logCellH d Y)
    (hρ : log (1 / varrho d Y) ≤ log 3 + log (nu d Y))
    (hν : exp 1 ≤ nu d Y)
    (hsmall : gainErrorConstant a K κ C * budgetWeight (nu d Y) ≤ (1/2:ℝ)) :
    0 < atomTheta d κ C Y ∧ atomTheta d κ C Y < 1 := by
  have hg := gain_ratio_error_at d hK hκ hC Y hH hh hρ hν
  have hd := gain_denominator_lower_at d K hκ Y hH hh
  have hθ := atomTheta_positive d κ hC (by omega : 0 < cellH d Y)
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

/-- The explicit linear coefficient for the full selected step. -/
def coverageStepConstant (a : ℕ) (K κ : ℝ) : ℝ :=
  1 / (2 * κ * log a) + 4 * K + 5

/-- `thm:rate`: one explicit logarithmic mass threshold gives
all gain tests, including a positive atom budget strictly below one.
-/
theorem coverage_gain_of_nu (d : MStarDataDiv a) {K κ C : ℝ}
    (hK : 0 ≤ K) (hκ : 0 < κ) (hC : 0 < C) (Y : ℕ)
    (hν : coverageNuThreshold a K κ C ≤ nu d Y)
    (hHlo : sqrt (lambda d Y) / 3 ≤ (cellH d Y : ℝ))
    (hHhi : (cellH d Y : ℝ) ≤ sqrt (lambda d Y)) :
    |1 - selectedGainRatio d (atomTheta d κ C) K (atomK d K κ) Y| ≤
        gainErrorConstant a K κ C * budgetWeight (nu d Y) ∧
      (blockStep d K κ Y : ℝ) ≤ coverageStepConstant a K κ * nu d Y ∧
        (0 ≤ selectedGainRatio d (atomTheta d κ C) K (atomK d K κ) Y ∧
          selectedGainRatio d (atomTheta d κ C) K (atomK d K κ) Y ≤ 2) ∧
            0 < atomTheta d κ C Y ∧ atomTheta d κ C Y < 1 := by
  have hgeom : coverageGeometryNuThreshold ≤ nu d Y := (le_max_left _ _).trans hν
  obtain ⟨hH, hlo, hhi, _, _⟩ := coverage_geometry_at d Y hgeom hHlo hHhi
  have hνe : exp 1 ≤ nu d Y := (le_max_left _ _).trans hgeom
  have hν1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hνe
  have hrough : coverageRoughnessNuThreshold ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hρ := (coverage_roughness_at d Y hν1 hrough).2.2.2
  have hbudget : weightedBudgetThreshold (gainErrorConstant a K κ C) ≤ nu d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hν)
  obtain ⟨hW, hsmall⟩ := weighted_budget_le_half_at hbudget
  have hgain := gain_ratio_error_at d hK hκ hC Y hH hlo hρ hνe
  change |1 - selectedGainRatio d (atomTheta d κ C) K (atomK d K κ) Y| ≤
      gainErrorConstant a K κ C * budgetWeight (nu d Y) at hgain
  have hstep := blockStep_le_const_nu_at d hK hκ Y hH hhi hνe (by linarith)
  have hbetween := atomTheta_between_zero_one_at d hK hκ hC Y hH hlo hρ hνe hsmall
  refine ⟨hgain, hstep, ?_, hbetween⟩
  have hh := abs_le.mp (hgain.trans (hsmall.trans (by norm_num : (1/2:ℝ) ≤ 1)))
  constructor <;> linarith

#print axioms inverse_le_budget_at
#print axioms L0_div_nu_budget_at
#print axioms gain_denominator_lower_at
#print axioms gain_ratio_error_at
#print axioms blockStep_le_const_nu_at
#print axioms atomTheta_between_zero_one_at
#print axioms coverage_gain_of_nu
end LambertDigits.Rates.Effective

import LambertDigits.Rates.ScalarBudget

/-! # Closed coverage budget for the optimized source -/
noncomputable section
open Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

/-- The enlarged bottom band, with the table-free Euler-product constant. -/
def rateBottomConstant (a B : ℕ) : ℝ :=
  max 1 (24 * logRatio a B / centralPoissonConstant)

theorem rateBottomConstant_pos (a B : ℕ) : 0 < rateBottomConstant a B :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem rateBottomConstant_large {B : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (hB : 2 ≤ B) :
    6 ≤ (centralPoissonConstant / (4 * logRatio a B)) * rateBottomConstant a B := by
  have ha := logRatio_pos d.two_le_a hB
  have hc := centralPoissonConstant_pos
  have hh := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ)
    (24 * logRatio a B / centralPoissonConstant))
    (show 0 ≤ centralPoissonConstant / (4 * logRatio a B) by positivity)
  have he : centralPoissonConstant / (4 * logRatio a B) *
      (24 * logRatio a B / centralPoissonConstant) = 6 := by field_simp <;> ring
  rwa [he] at hh

/-- The true selected source has a quantitative coverage deficit. -/
theorem optimizedData_coverage_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hlarge : 6 ≤ (centralPoissonConstant/(4*logRatio a B))*K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop,
      (optimizedData d B K κ).coverageDeficit B Y ≤ C * budgetWeight (nu d Y) := by
  let angle := logRatio a B
  let Cθ := paperAtomConstant angle κ (paperReserveConstant angle)
  let θ := atomTheta d κ Cθ
  have ha : 0 < angle := logRatio_pos d.two_le_a hB
  have hCθ : 0 < Cθ := paperAtomConstant_pos ha (paperReserveConstant_pos ha)
  have hgain := gain_ratio_error_eventually d hK.le hκ hCθ
  have hGpos := gainErrorConstant_pos d (C := Cθ) hK.le hκ
  have hsmall : ∀ᶠ Y in atTop, gainErrorConstant a K κ Cθ * budgetWeight (nu d Y) ≤ 1 := by
    have hl := (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul (gainErrorConstant a K κ Cθ)
    simpa only [mul_zero, Function.comp_apply] using
      hl.eventually_le_const (by norm_num : gainErrorConstant a K κ Cθ * 0 < (1 : ℝ))
  have hgain2 : ∀ᶠ Y in atTop,
      0 ≤ selectedGainRatio d θ K (atomK d K κ) Y ∧
        selectedGainRatio d θ K (atomK d K κ) Y ≤ 2 := by
    filter_upwards [hgain,hsmall] with Y hg hs
    have h := abs_le.mp (hg.trans hs)
    change -1 ≤ 1 - selectedGainRatio d θ K (atomK d K κ) Y ∧
      1 - selectedGainRatio d θ K (atomK d K κ) Y ≤ 1 at h
    constructor <;> linarith
  obtain ⟨A,hA,hcov⟩ := selectedData_coverageDeficit_le_explicit d hB θ hK
    (atomK d K κ) (angle := angle) rfl hgain2
  let Cstep := 1 / (2 * κ * log a) + 4 * K + 5
  have hloga : 0 < log a := log_pos (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega))
  have hCstep : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  obtain ⟨Cc,hCc,hCrate⟩ := coverageLoss_le_budget_eventually d hA hK ha hlarge hCstep
    (blockStep_le_const_nu_eventually d hK.le hκ)
  refine ⟨gainErrorConstant a K κ Cθ + 2 * Cc / angle, by positivity, ?_⟩
  filter_upwards [hgain,hcov,hCrate] with Y hg hc hr
  change (optimizedData d B K κ).coverageDeficit B Y ≤
    |1 - selectedGainRatio d θ K (atomK d K κ) Y| +
      2 * coverageLoss d A K angle (atomK d K κ) Y / angle at hc
  change |1 - selectedGainRatio d θ K (atomK d K κ) Y| ≤
    gainErrorConstant a K κ Cθ * budgetWeight (nu d Y) at hg
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)) ha.le
  have hsum := hc.trans (add_le_add hg hh)
  convert hsum using 1 <;> ring

#print axioms optimizedData_coverage_rate
end LambertDigits.Rates.Arithmetic

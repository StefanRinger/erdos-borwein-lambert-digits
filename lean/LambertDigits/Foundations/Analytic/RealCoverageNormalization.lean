import LambertDigits.Foundations.Analytic.RealCoverageStep

/-! Literal cell and full-bottom counting for real Y.
The source and mean remain real; only the paper's integer endpoints,
word length, and quotient H/(k+L0) are rounded. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the real scale is negligible relative to the actual word length.
-/
theorem scaleDivWordLengthTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => scale Y / (wordLength scale Y : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y => 1 / scale Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hscale
  have h := hi.div (wordLengthDivScaleSquareTendstoOne scale hscale) (by norm_num)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [hscale.eventually_gt_atTop 0,
    (wordLengthTendsto scale hscale).eventually_gt_atTop 0] with Y hs hL
  have hL0 : (wordLength scale Y : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  change (1 / scale Y) / ((wordLength scale Y : ℝ) / scale Y^2) = _
  field_simp [hs.ne', hL0]

/-- Paper: lem:coverage (Lemma F.18), the unchanged real mean contributes a vanishing boundary fraction.
-/
theorem meanDivWordLengthTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => mean Y / (wordLength scale Y : ℝ)) atTop (𝓝 0) := by
  have hu := (scaleDivWordLengthTendstoZero scale hscale).const_mul 2
  simp only [mul_zero] at hu
  apply squeeze_zero' (g := fun Y => 2 * (scale Y / (wordLength scale Y : ℝ)))
  · filter_upwards [(meanTendsto scale mean hscale hmean).eventually_ge_atTop 0] with Y hm
    exact div_nonneg hm (Nat.cast_nonneg _)
  · filter_upwards [hmean] with Y hm
    have h := div_le_div_of_nonneg_right hm.2 (Nat.cast_nonneg (wordLength scale Y) : (0 : ℝ) ≤ _)
    simpa only [mul_div_assoc] using h
  · exact hu

/-- Paper: lem:coverage (Lemma F.18), cell boundary losses are negligible relative to the true word length.
-/
theorem cellHeightDivWordLengthTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (cellHeight mean Y : ℝ) / (wordLength scale Y : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Y => by positivity) _
    (meanDivWordLengthTendstoZero scale mean hscale hmean)
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 1,
    (meanTendsto scale mean hscale hmean).eventually_ge_atTop 0] with Y hH hm
  have hHr : (1 : ℝ) ≤ cellHeight mean Y := by exact_mod_cast hH
  have hsq := poissonCellHeight_sq_le hm
  have hle : (cellHeight mean Y : ℝ) ≤ mean Y := by
    change (cellHeight mean Y : ℝ)^2 ≤ mean Y at hsq
    nlinarith
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Paper: lem:coverage (Lemma F.18), literal full cells cover the expected asymptotic length.
-/
theorem fullCellCountLengthTendsto (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 ≤ angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (fullCellCount scale mean angle Y : ℝ) * (cellHeight mean Y : ℝ) /
      (wordLength scale Y : ℝ)) atTop (𝓝 angle) := by
  have hlo := ((meanDivWordLengthTendstoZero scale mean hscale hmean).const_mul 2).neg.add_const angle
  have hlo' := hlo.sub ((cellHeightDivWordLengthTendstoZero scale mean hscale hmean).const_mul 5)
  simp only [mul_zero, neg_zero, zero_add, sub_zero] at hlo'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' tendsto_const_nhds
  · filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
      (wordLengthTendsto scale hscale).eventually_gt_atTop 0,
      (meanTendsto scale mean hscale hmean).eventually_ge_atTop 0] with Y hH hL hm
    have h := (LambertDigits.Normality.Divergence.Exponential.paperCellNumbers_length_bounds
      (L := wordLength scale Y) hangle hm hH).1
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (wordLength scale Y) : (0 : ℝ) ≤ _)
    have hL0 : (wordLength scale Y : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simpa only [fullCellCount, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hL0,
      neg_mul, neg_div, neg_add_eq_sub] using hh
  · filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
      (wordLengthTendsto scale hscale).eventually_gt_atTop 0,
      (meanTendsto scale mean hscale hmean).eventually_ge_atTop 0] with Y hH hL hm
    have h := (LambertDigits.Normality.Divergence.Exponential.paperCellNumbers_length_bounds
      (L := wordLength scale Y) hangle hm hH).2
    have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (wordLength scale Y) : (0 : ℝ) ≤ _)
    have hL0 : (wordLength scale Y : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    simpa only [fullCellCount, mul_div_cancel_right₀ _ hL0] using hh

/-- Paper: lem:coverage (Lemma F.18), the actual floor H/(k+L0) loses a vanishing fraction.
-/
theorem floorBlockFractionTendstoOne (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => ((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) *
      (blockStep a κ scale mean Y : ℝ) / (cellHeight mean Y : ℝ)) atTop (𝓝 1) := by
  have hlo := (blockStepDivCellHeightTendstoZero a κ scale mean ha hκ hscale hmean).const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
      blockStepPosEventually a κ scale mean hscale] with Y hH hS
    exact (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.floor_block_fraction_bounds hH hS).1
  · filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
      blockStepPosEventually a κ scale mean hscale] with Y hH hS
    exact (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.floor_block_fraction_bounds hH hS).2

/-- Paper: lem:coverage (Lemma F.18), the exact full-bottom count has the literal angle normalization.
-/
theorem fullBottomCountNormalizedTendsto (a κ : ℝ) (scale mean : ℝ → ℝ) {angle : ℝ}
    (ha : 1 < a) (hκ : 0 < κ) (hangle : 0 ≤ angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (fullBottomCount a κ scale mean angle Y : ℝ) *
      (blockStep a κ scale mean Y : ℝ) / (wordLength scale Y : ℝ)) atTop (𝓝 angle) := by
  have h := (fullCellCountLengthTendsto scale mean hangle hscale hmean).mul
    (floorBlockFractionTendstoOne a κ scale mean ha hκ hscale hmean)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y hH
  have hH0 : (cellHeight mean Y : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  change (fullCellCount scale mean angle Y : ℝ) * (cellHeight mean Y : ℝ) /
    (wordLength scale Y : ℝ) * (((cellHeight mean Y / blockStep a κ scale mean Y : ℕ) : ℝ) *
      (blockStep a κ scale mean Y : ℝ) / (cellHeight mean Y : ℝ)) = _
  simp only [fullBottomCount, Nat.cast_mul]
  field_simp

end LambertDigits.Foundations.Analytic.RealCoverage

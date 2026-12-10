import LambertDigits.Foundations.Analytic.RealCoverageSmallParameters

/-! A sufficient bound for the actual rounded atom gap.
the corresponding statement only needs step = O(nu) and step/H -> 0; no information-gain
asymptotic is postulated or imported into this real-scale argument.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the actual logarithmic gap argument.
-/
theorem gapArgumentEq (a κ : ℝ) {H : ℕ} (hH : 0 < H) :
    Real.log (1 / cellWidth κ H) / Real.log a =
      Real.log (H : ℝ) / (2 * κ * Real.log a) := by
  unfold cellWidth
  rw [one_div, Real.log_inv, Real.log_rpow (Nat.cast_pos.mpr hH)]
  ring

/-- Paper: lem:coverage (Lemma F.18), the literal rounded block step has logarithmic size.
-/
theorem blockStepLeConstLogScaleEventually (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, (blockStep a κ scale mean Y : ℝ) ≤
      (1 / (2 * κ * Real.log a) + 2) * logScale scale Y := by
  have hsmall := (toleranceDivLogScaleTendstoZero scale hscale).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hsmall, (logScaleTendsto scale hscale).eventually_ge_atTop 1,
    (cellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 1,
    logCellHeightLeLogScaleEventually scale mean hscale hmean] with Y hL hnu hH hlog
  have hlogpos := Real.log_pos ha
  have hnu0 : 0 < logScale scale Y := by linarith
  have hL' := (div_le_iff₀ hnu0).mp hL
  have hH0 : 0 < cellHeight mean Y := by omega
  have harg : 0 ≤ Real.log (1 / cellWidth κ (cellHeight mean Y)) / Real.log a := by
    rw [gapArgumentEq a κ hH0]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)
  have hceil := (Nat.ceil_lt_add_one harg).le
  have hargle := div_le_div_of_nonneg_right hlog
    (by positivity : 0 ≤ 2 * κ * Real.log a)
  rw [← gapArgumentEq a κ hH0] at hargle
  simp only [blockStep, atomGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have he : logScale scale Y / (2 * κ * Real.log a) =
      (1 / (2 * κ * Real.log a)) * logScale scale Y := by ring
  rw [he] at hargle
  nlinarith

/-- Paper: lem:coverage (Lemma F.18), the actual block step is eventually positive.
-/
theorem blockStepPosEventually (a κ : ℝ) (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop, 0 < blockStep a κ scale mean Y := by
  filter_upwards [(toleranceTendsto scale hscale).eventually_gt_atTop 0] with Y hL
  dsimp only [blockStep]
  omega

/-- Paper: lem:coverage (Lemma F.18), the actual rounded step is negligible in a cell.
-/
theorem blockStepDivCellHeightTendstoZero (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (blockStep a κ scale mean Y : ℝ) / (cellHeight mean Y : ℝ))
      atTop (𝓝 0) := by
  let A := 1 / (2 * κ * Real.log a) + 2
  have hu := (logScaleDivCellHeightTendstoZero scale mean hscale hmean).const_mul A
  simp only [mul_zero] at hu
  apply squeeze_zero' (g := fun Y => A * (logScale scale Y / (cellHeight mean Y : ℝ)))
  · exact Eventually.of_forall (fun Y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [blockStepLeConstLogScaleEventually a κ scale mean ha hκ hscale hmean] with Y hY
    have h := div_le_div_of_nonneg_right hY (Nat.cast_nonneg (cellHeight mean Y) : (0 : ℝ) ≤ _)
    simpa only [A, mul_div_assoc] using h
  · exact hu

end LambertDigits.Foundations.Analytic.RealCoverage

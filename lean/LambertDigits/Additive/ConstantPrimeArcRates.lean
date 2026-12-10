import LambertDigits.Additive.ConstantPrimeArcSource
import LambertDigits.Collision.LowFrequencyRates

/-! # Explicit vanishing rates after the fixed residue period is chosen -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Topology
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- The actual weighted-model coupling and fixed-period counting rate,
already summed over all source gaps. -/
def fixedPeriodModelSumRate (q : ℕ) (X : ℝ) : ℝ :=
  (H X : ℝ) * (16 / lambda X ^ 4 + (2 * (q : ℝ) + 1) / sqrt X)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The fixed period is outside the limit, so its original-source counting
error vanishes even after all source gaps are summed. -/
theorem fixedPeriodModelSumRateTendsto (q : ℕ) :
    Tendsto (fixedPeriodModelSumRate q) atTop (𝓝 0) := by
  have h := (H_div_lambda_four_tendsto.const_mul 16).add
    (H_div_sqrt_tendsto.const_mul (2 * (q : ℝ) + 1))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [] with X
  unfold fixedPeriodModelSumRate
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted-model rate is bounded uniformly on the full inner
real-scale interval. -/
theorem fixedPeriodModelSumRateAtInner (q : ℕ) {X u : ℝ}
    (hX : 0 < sqrt X) (hu : sqrt X ≤ u) :
    (H X : ℝ) * (16 / lambda X ^ 4 + (2 * (q : ℝ) + 1) / u) ≤
      fixedPeriodModelSumRate q X := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hX hu)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine outer-prime rest and the fixed bounded periodic correction
are both negligible relative to the actual kernel width. -/
theorem constantPrimeArcRadiusOverWidth (weight : ℕ → ℕ) (c P k : ℕ) :
    Tendsto (fun X => constantPrimeArcRadius weight c P k X / L₀ X) atTop (𝓝 0) := by
  have hfixed : Tendsto (fun X =>
      (2 * (constantPrimeRemainderBound weight c P k : ℝ) / c) / L₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L₀_tendsto
  simpa only [constantPrimeArcRadius, add_div, add_zero] using w_div_L₀_tendsto.add hfixed

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual derivative-envelope coefficient also tends to zero. -/
theorem constantPrimeArcRadiusOverWidthSq (weight : ℕ → ℕ) (c P k : ℕ) :
    Tendsto (fun X => constantPrimeArcRadius weight c P k X / (L₀ X) ^ 2)
      atTop (𝓝 0) := by
  have h := (constantPrimeArcRadiusOverWidth weight c P k).mul inv_L₀_tendsto
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [] with X
  simp only [div_eq_mul_inv]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The existing small-shift kernel estimate eventually applies to the whole
actual rest radius on every real outer scale. -/
theorem constantPrimeArcRadiusEventuallyLeWidth (weight : ℕ → ℕ) (c P k : ℕ) :
    ∀ᶠ X : ℝ in atTop, constantPrimeArcRadius weight c P k X ≤ L₀ X := by
  filter_upwards [L₀_tendsto.eventually_gt_atTop 0,
    (constantPrimeArcRadiusOverWidth weight c P k).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with X hL hratio
  exact ((div_lt_one hL).mp hratio).le

/-- The complete actual low-frequency model majorant. The profile main
term has no factor H; H occurs only in the coupling and bad-event rates. -/
def constantPrimeArcModelError (weight : ℕ → ℕ) (c P k : ℕ) (CK CR X : ℝ) : ℝ :=
  (3 * (c : ℝ) * CR) * (constantPrimeArcRadius weight c P k X / L₀ X) +
    (CR * (constantPrimeArcRadius weight c P k X / (L₀ X) ^ 2)) * modelSumsRate X +
    (CK / L₀ X) * fixedPeriodModelSumRate (LambertDigits.Binary.typeModulus c P k) X +
    (2 * CK) * ((H X : ℝ) * globalBeta X / L₀ X)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every term of the explicit genuine model majorant vanishes after the
periodic truncation has been fixed. -/
theorem constantPrimeArcModelErrorTendsto (weight : ℕ → ℕ) (c P k : ℕ) (CK CR : ℝ) :
    Tendsto (constantPrimeArcModelError weight c P k CK CR) atTop (𝓝 0) := by
  have h1 := (constantPrimeArcRadiusOverWidth weight c P k).const_mul (3 * (c : ℝ) * CR)
  have h2 := ((constantPrimeArcRadiusOverWidthSq weight c P k).const_mul CR).mul
    model_sums_rate_tendsto
  have h3 : Tendsto (fun X => (CK / L₀ X) *
      fixedPeriodModelSumRate (LambertDigits.Binary.typeModulus c P k) X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (inv_L₀_tendsto.const_mul CK).mul
        (fixedPeriodModelSumRateTendsto (LambertDigits.Binary.typeModulus c P k))
  have h4 := H_mul_globalBeta_div_L₀_tendsto.const_mul (2 * CK)
  unfold constantPrimeArcModelError
  simpa only [mul_zero, add_zero] using ((h1.add h2).add h3).add h4

end LambertDigits.Additive

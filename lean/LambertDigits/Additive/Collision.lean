import LambertDigits.Additive.HighFrequency
import LambertDigits.Additive.LowFrequency

/-! # The collision limit for tame additive functions at every real scale -/

noncomputable section
open Filter LambertDigits.Collision LambertDigits.Additive.Model
open scoped Topology

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the tame collision input
uniformly throughout the complete square-root window. -/
theorem tameCollisionUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
      |C_f f u - 1 / 2| ≤ ε := by
  obtain ⟨C, hC1, hC⟩ := hz
  filter_upwards [low_frequency_f_uniform hf C hC1 hC (ε / 4) (by positivity),
    additiveHighFrequencyUniform hAS (ε / 4) (by positivity),
    (far_error_f_tendsto C hC1).eventually
      (ge_mem_nhds (show 0 < ε / 4 by positivity)),
    H_sq_div_sqrt_tendsto.eventually
      (ge_mem_nhds (show 0 < ε / 4 by positivity)),
    L₀_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ)]
      with X hLow hHigh hFar hEnd hL hX
  intro u hu huX
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hsqrt : 0 < Real.sqrt X :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX)
  have h := absolute_plus_f_le_frequency_error f hL hu0
  have hfar := far_f_le hf.additive hC1 hC hu1 huX
  have hend : (LambertDigits.Collision.H X : ℝ) ^ 2 / u ≤
      (LambertDigits.Collision.H X : ℝ) ^ 2 / Real.sqrt X :=
    div_le_div_of_nonneg_left (sq_nonneg _) hsqrt hu
  have hlo := hLow u hu huX
  have hhi := hHigh f hf u hu huX
  linarith

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the collision constant
one half for a tame additive function through all real scales. -/
theorem tameCollisionTendsto (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {f : ℕ → ℕ} (hf : Class f) (hz : tame f) :
    Tendsto (C_f f) atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tameCollisionUniform hAS hf hz (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with u h hu
  have hsmall := h u (Real.sqrt_le_self_iff.mpr (Or.inr hu)) le_rfl
  simpa only [Real.dist_eq] using hsmall.trans_lt (half_lt_self hε)

end LambertDigits.Additive

#check @LambertDigits.Additive.tameCollisionUniform
#check @LambertDigits.Additive.tameCollisionTendsto
#print axioms LambertDigits.Additive.tameCollisionUniform
#print axioms LambertDigits.Additive.tameCollisionTendsto

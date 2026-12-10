module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

public section
noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Correlation.Scale

theorem pair_lower_value_of_normalization
    {M A r c e q : ℝ → ℝ} {a ρ c₀ : ℝ} (hρ : 0 < ρ) (hc₀ : 0 < c₀)
    (hA : Tendsto A atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 ρ))
    (hc : Tendsto c atTop (𝓝 c₀))
    (he : Tendsto e atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0))
    (hpair : ∀ᶠ Y in atTop, A Y ≤ (c Y * (M Y + q Y) + e Y) * r Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y in atTop, (a / ρ) / c₀ - ε ≤ M Y := by
  let L (Y : ℝ) := (A Y / r Y - e Y) / c Y - q Y
  have hL : Tendsto L atTop (𝓝 ((a / ρ) / c₀)) := by
    simpa only [L, sub_zero, Pi.div_apply] using
      (((hA.div hr hρ.ne').sub he).div hc hc₀.ne').sub hq
  filter_upwards [hL.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    hr.eventually (lt_mem_nhds hρ), hc.eventually (lt_mem_nhds hc₀), hpair] with Y hY hrY hcY hp
  refine hY.le.trans ?_
  unfold L
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hcY).mpr
  linarith only [(div_le_iff₀ hrY).mpr hp]

#check @pair_lower_value_of_normalization
#print axioms pair_lower_value_of_normalization
end LambertDigits.Correlation.Scale

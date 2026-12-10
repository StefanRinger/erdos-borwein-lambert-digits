import LambertDigits.Pairs.Logarithmic.Restricted
import LambertDigits.Pairs.Logarithmic.Window

/-! # The cumulative pair bound without a literature parameter

This assembly connects the restricted
dilation lower bound to finite telescoping. No lower bound
for Cplus or Cminus at an individual scale is asserted. Neither EPS III
nor the correlation import is an input.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.Logarithmic

theorem pairs_lower_half :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (1 / 2 - ε) * x ≤ (N2 x : ℝ) := by
  apply n2_lower_bound_from_dilation_means (1 / 2)
  intro η hη0 hη4 δ hδ
  obtain ⟨Y₀, _, hY₀⟩ :=
    collision_mean_restricted_plus η hη0 hη4 δ hδ
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  exact hY₀ Y hY

theorem pairs_lower_half_minus :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (1 / 2 - ε) * x ≤ (N2minus x : ℝ) := by
  apply n2_minus_lower_bound_from_dilation_means (1 / 2)
  intro η hη0 hη4 δ hδ
  obtain ⟨Y₀, _, hY₀⟩ :=
    collision_mean_restricted_minus η hη0 hη4 δ hδ
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  exact hY₀ Y hY

#print axioms pairs_lower_half
#print axioms pairs_lower_half_minus

end LambertDigits.Pairs.Logarithmic

import LambertDigits.Pairs.Logarithmic.Definitions
import LambertDigits.Pairs.EqualValues.Endpoints

/-! # EPS III: the upper order, also on the finite initial segment

Only this module of the new lower/upper pair
branch uses the existing EPS-III proof.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.Logarithmic

theorem pairs_upper_order_eventually :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (N2 x : ℝ) ≤ C * x :=
  LambertDigits.Pairs.EqualValues.epsLinear

/-- Enlarging the existing EPS constant to all real x ≥ 1. -/
theorem pairs_upper_order :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (N2 x : ℝ) ≤ C * x := by
  obtain ⟨C, hC, x0, hx0, hbound⟩ := pairs_upper_order_eventually
  let K : ℝ := max C (N2 x0 : ℝ)
  have hK : 0 < K := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro x hx
  by_cases hxx0 : x0 ≤ x
  · exact (hbound x hxx0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hmono : (N2 x : ℝ) ≤ (N2 x0 : ℝ) := by
      exact_mod_cast N2_mono (le_of_not_ge hxx0)
    calc
      (N2 x : ℝ) ≤ (N2 x0 : ℝ) := hmono
      _ ≤ K := le_max_right _ _
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * x := mul_le_mul_of_nonneg_left hx hK.le

theorem pairs_quotient_upper_bounded :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => (N2 x : ℝ) / x) := by
  obtain ⟨C, hC, hbound⟩ := pairs_upper_order
  refine ⟨C, ?_⟩
  change ∀ᶠ x : ℝ in atTop, (N2 x : ℝ) / x ≤ C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (div_le_iff₀ (by linarith : 0 < x)).mpr (hbound x hx)

end LambertDigits.Pairs.Logarithmic

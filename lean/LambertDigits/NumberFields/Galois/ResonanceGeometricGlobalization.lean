import LambertDigits.NumberFields.Galois.ResonanceLowerBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Prefix lower bounds from arbitrary fixed geometric intervals -/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Galois

theorem geometric_increment_iterate (A : ℝ → ℝ) (b α Y₀ : ℝ)
    (hα : 1 ≤ α) (hA : ∀ x, 0 ≤ A x)
    (hstep : ∀ Y, Y₀ ≤ Y → b * (α - 1) * Y ≤ A (α * Y) - A Y) :
    ∀ k : ℕ, ∀ Y : ℝ, Y₀ ≤ Y → 0 ≤ Y →
      b * (α ^ k - 1) * Y ≤ A (α ^ k * Y) := by
  intro k
  induction k with
  | zero =>
      intro Y _ _
      simpa using hA Y
  | succ k ih =>
      intro Y hY₀ hY
      have hp : 1 ≤ α ^ k := one_le_pow₀ hα
      have hlarge : Y₀ ≤ α ^ k * Y :=
        hY₀.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hY)
      have hs := hstep (α ^ k * Y) hlarge
      have hi := ih Y hY₀ hY
      have he : α ^ (k + 1) * Y = α * (α ^ k * Y) := by rw [pow_succ]; ring
      rw [he]
      have hsum : b * (α ^ (k + 1) - 1) * Y =
          b * (α ^ k - 1) * Y + b * (α - 1) * (α ^ k * Y) := by rw [pow_succ]; ring
      rw [hsum]
      linarith

/-- The number of intervals is fixed first. Thus no uniformity in a
growing geometric sum, and no convergence of A(X)/X, is assumed. -/
theorem global_lower_of_geometric_increment (A : ℝ → ℝ) (b α Y₀ : ℝ)
    (hα : 1 < α) (hY₀ : 1 ≤ Y₀) (hA : ∀ x, 0 ≤ A x)
    (hstep : ∀ Y, Y₀ ≤ Y → b * (α - 1) * Y ≤ A (α * Y) - A Y)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (b - ε) * X ≤ A X := by
  have hlim : Tendsto (fun k : ℕ => b * (1 - (α ^ k)⁻¹)) atTop (𝓝 b) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hα))).const_mul b
    simpa only [sub_zero, mul_one, Function.comp_apply] using hh
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (show b - ε < b by linarith))).exists
  have hp : 0 < α ^ k := pow_pos (by linarith) _
  filter_upwards [eventually_ge_atTop (Y₀ * α ^ k)] with X hX
  have hY : Y₀ ≤ X / α ^ k := (le_div_iff₀ hp).mpr hX
  have hy : 0 ≤ X / α ^ k := by linarith
  have hit := geometric_increment_iterate A b α Y₀ hα.le hA hstep k (X / α ^ k) hY hy
  have hxeq : α ^ k * (X / α ^ k) = X := by field_simp
  rw [hxeq] at hit
  have hX0 : 0 ≤ X := by
    have hh := mul_nonneg (show 0 ≤ Y₀ by linarith) hp.le
    exact hh.trans hX
  calc
    (b - ε) * X ≤ (b * (1 - (α ^ k)⁻¹)) * X := mul_le_mul_of_nonneg_right hk.le hX0
    _ = b * (α ^ k - 1) * (X / α ^ k) := by field_simp
    _ ≤ A X := hit

#print axioms global_lower_of_geometric_increment
end LambertDigits.NumberFields.Galois

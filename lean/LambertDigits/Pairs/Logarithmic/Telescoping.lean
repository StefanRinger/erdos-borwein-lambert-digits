import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restricted increments and cumulative pair bounds

This is the elementary step from increments to a cumulative bound.
Function `N` represents a cumulative pair count. A bound for `N` is
obtained from increments at `Y/q` and `Y`; no pointwise lower bound
for the collision function at an individual scale is asserted.

This file is independent of EPS III and the correlation import.
-/

open Filter
open scoped Topology

namespace LambertDigits.Pairs.Logarithmic
namespace Telescoping

/-- The mass of the first `J` geometric blocks: `q +... + q^J`.
-/
def geometricMass (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => q * (1 + geometricMass q J)

@[simp] theorem geometric_mass_zero (q : ℝ) :
    geometricMass q 0 = 0 := rfl

@[simp] theorem geometric_mass_succ (q : ℝ) (J : ℕ) :
    geometricMass q (J + 1) = q * (1 + geometricMass q J) := rfl

/-- The closed form, with the missing geometric tail visible. -/
theorem geometric_mass_eq {q : ℝ} (hq : q ≠ 1) (J : ℕ) :
    geometricMass q J = q * (1 - q ^ J) / (1 - q) := by
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  induction J with
  | zero => simp [geometricMass]
  | succ J ih =>
    rw [geometric_mass_succ, ih, pow_succ]
    field_simp [hden]
    <;> ring

/-- Taking the limit only after fixing the dilation width. -/
theorem geometric_mass_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geometricMass q) atTop (𝓝 (q / (1 - q))) := by
  have hp : Tendsto (fun J : ℕ => q ^ J) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hclosed : geometricMass q =
      (fun J : ℕ => q * (1 - q ^ J) / (1 - q)) :=
    funext (geometric_mass_eq (ne_of_lt hq1))
  rw [hclosed]
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hq : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  simpa only [sub_zero, mul_one] using
    ((hq.mul (hone.sub hp)).div_const (1 - q))

/-- Every fixed finite telescoping segment holds eventually.

The threshold may depend on `q`, `c`, `J` and `N`. Neither an upper bound
for `N` nor even monotonicity is needed for this conclusion. -/
theorem finite_telescoping (N : ℝ → ℝ) {q c : ℝ} (hq : 0 < q)
    (hN : ∀ᶠ x in atTop, 0 ≤ N x)
    (hinc : ∀ᶠ Y in atTop, c * Y ≤ N (Y / q) - N Y) (J : ℕ) :
    ∀ᶠ x in atTop, c * x * geometricMass q J ≤ N x := by
  induction J with
  | zero => simpa only [geometric_mass_zero, mul_zero] using hN
  | succ J ih =>
    have hscale : Tendsto (fun x : ℝ => q * x) atTop atTop :=
      tendsto_id.const_mul_atTop hq
    filter_upwards [hscale.eventually hinc, hscale.eventually ih] with x hstep hprev
    have hcancel : q * x / q = x := by
      field_simp [ne_of_gt hq]
      <;> ring
    rw [hcancel] at hstep
    rw [geometric_mass_succ]
    nlinarith only [hstep, hprev]

/-- After finite telescoping, the number of blocks may tend to infinity.
The constant is `c*q/(1-q)`, not yet `c`. -/
theorem lower_bound_fixed_q (N : ℝ → ℝ) {q c b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hN : ∀ᶠ x in atTop, 0 ≤ N x)
    (hinc : ∀ᶠ Y in atTop, c * Y ≤ N (Y / q) - N Y)
    (hb : b < c * (q / (1 - q))) :
    ∀ᶠ x in atTop, b * x ≤ N x := by
  have hmass := (geometric_mass_tendsto hq0 hq1).const_mul c
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, b < c * geometricMass q J :=
    ((tendsto_order.mp hmass).1 b hb).exists
  filter_upwards [finite_telescoping N hq0 hN hinc J,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  calc
    b * x ≤ (c * geometricMass q J) * x :=
      mul_le_mul_of_nonneg_right hJ.le hx0
    _ = c * x * geometricMass q J := by ring
    _ ≤ N x := hx

/-- Restricted dilations give the full cumulative lower bound.
The order is fixed `η`, fixed finite block count, scale limit,
block count, and finally `η ↓ 0`.

The input is an eventual increment bound, not a cumulative density
assumption. In the arithmetic argument it must be derived separately
from the restricted dilation average. -/
theorem cumulative_lower_bound_eventually (N : ℝ → ℝ) (Γ : ℝ)
    (hN : ∀ᶠ x in atTop, 0 ≤ N x)
    (hinc : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ δ : ℝ, 0 < δ →
        ∀ᶠ Y in atTop,
          (Γ - δ) * Y ≤ N (Y / ((1 - η) / 2)) - N Y) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, (Γ - ε) * x ≤ N x := by
  intro ε hε
  by_cases hsmall : Γ ≤ ε
  · filter_upwards [hN, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall) hx0).trans hx
  · have hεΓ : ε < Γ := lt_of_not_ge hsmall
    have hΓ : 0 < Γ := hε.trans hεΓ
    let η : ℝ := min (1 / 8) (ε / (8 * Γ))
    let q : ℝ := (1 - η) / 2
    have hη0 : 0 < η := by
      dsimp [η]
      exact lt_min (by norm_num) (div_pos hε (by positivity))
    have hη8 : η ≤ 1 / 8 := min_le_left _ _
    have hη4 : η < 1 / 4 := by linarith
    have hηε : η ≤ ε / (8 * Γ) := min_le_right _ _
    have hprod : η * (8 * Γ) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 8 * Γ)).mp hηε
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hcoef : Γ - ε < (Γ - ε / 2) * (q / (1 - q)) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ (sub_pos.mpr hq1)).mpr
      dsimp [q]
      nlinarith [mul_nonneg hε.le hη0.le]
    exact lower_bound_fixed_q N hq0 hq1 hN
      (hinc η hη0 hη4 (ε / 2) (by positivity)) hcoef

/-- The explicit `ε`-threshold form of the cumulative conclusion. -/
theorem cumulative_lower_bound (N : ℝ → ℝ) (Γ : ℝ)
    (hN : ∀ᶠ x in atTop, 0 ≤ N x)
    (hinc : ∀ η : ℝ, 0 < η → η < 1 / 4 →
      ∀ δ : ℝ, 0 < δ →
        ∀ᶠ Y in atTop,
          (Γ - δ) * Y ≤ N (Y / ((1 - η) / 2)) - N Y) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (Γ - ε) * x ≤ N x := by
  intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (cumulative_lower_bound_eventually N Γ hN hinc ε hε)
  refine ⟨max 1 X, le_max_left _ _, ?_⟩
  intro x hx
  exact hX x ((le_max_right _ _).trans hx)

#print axioms geometric_mass_eq
#print axioms geometric_mass_tendsto
#print axioms finite_telescoping
#print axioms lower_bound_fixed_q
#print axioms cumulative_lower_bound_eventually
#print axioms cumulative_lower_bound

end Telescoping
end LambertDigits.Pairs.Logarithmic

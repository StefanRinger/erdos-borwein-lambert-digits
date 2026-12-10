import LambertDigits.Applications.Extensions.D4MomentApproximation
import LambertDigits.Applications.Extensions.D4LocalMoment
import LambertDigits.Applications.Extensions.D4CappedMoment
import LambertDigits.Applications.Extensions.Assumptions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The actual full summable moment follows from the uniform finite CRT
bound. The intermediate cap bound is explicitly exposed and discharged
by the proved actual finite model at the final theorem. -/

noncomputable section
open Finset Filter LambertDigits.Binary
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), each finite
actual weighted bundle inherits the uniform finite-CRT moment bound. -/
theorem d4PartialMarkMomentBoundOfCapped
    (hcap : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k →
      d4CappedUnitMoment P k ≤ d4FullMomentConstant) (M : ℕ) :
    d4PartialMarkMoment M ≤ d4FullMomentConstant := by
  have hzero : Tendsto (fun P : ℕ =>
      2 * (∑ u ∈ range M, (u : ℝ)) * badTypeError P (2 * P)) atTop (𝓝 0) := by
    simpa using badTypeError_diagonal_tendsto_zero.const_mul
      (2 * (∑ u ∈ range M, (u : ℝ)))
  have hlim : Tendsto (fun P : ℕ => d4FullMomentConstant +
      2 * (∑ u ∈ range M, (u : ℝ)) * badTypeError P (2 * P)) atTop
      (𝓝 d4FullMomentConstant) := by simpa using hzero.const_add d4FullMomentConstant
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with P hP
  have herr := (le_abs_self (d4PartialMarkMoment M -
    d4CappedPartialMarkMoment M P (2 * P))).trans
      (d4PartialMarkMomentCappedError M P (2 * P))
  have hfinite := d4CappedPartialMarkMomentLe M P (2 * P)
  have hbound := hcap P (2 * P) hP (by omega)
  linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2), an explicit
uniform finite CRT bound implies the full original weighted summability
and the literal strict bound 1762. -/
theorem d4FullMarkMomentBoundOfCapped
    (hcap : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k →
      d4CappedUnitMoment P k ≤ d4FullMomentConstant) :
    D4FullMarkMomentBound d4MarkDensity := by
  have hnonneg (u : ℕ) : 0 ≤ (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1) :=
    mul_nonneg (Nat.cast_nonneg u)
      (add_nonneg (d4MarkDensityNonnegative u 0) (d4MarkDensityNonnegative u 1))
  have hrange (M : ℕ) :
      (∑ u ∈ range M, (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1)) ≤
        d4FullMomentConstant := d4PartialMarkMomentBoundOfCapped hcap M
  exact ⟨summable_of_sum_range_le hnonneg hrange, tsum_nonneg hnonneg,
    (Real.tsum_le_of_sum_range_le hnonneg hrange).trans_lt d4FullMomentConstantLt⟩

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the original
full weighted mark law is summable and has first moment strictly less
than 1762, after every prime, valuation and mark cutoff is removed. -/
theorem d4FullMarkMomentBound : D4FullMarkMomentBound d4MarkDensity :=
  d4FullMarkMomentBoundOfCapped
    (fun P k hP _hk => d4CappedUnitMomentBound P k hP)

end LambertDigits.Applications.Extensions

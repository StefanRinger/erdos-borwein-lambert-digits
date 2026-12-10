import LambertDigits.Divisors.PatternCoefficients
import LambertDigits.Divisors.FractionalBilateral
import LambertDigits.Divisors.Moments
import LambertDigits.Divisors.TraceKernel

/-! # Convergence of the actual filters at a fixed residue pattern -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the complete integer coefficient
at a compatible residue pattern, including its periodic multiplier.
-/
def patternCoefficient (c : ℕ → ℤ) (r : PositiveResidues)
    (D : ℤ → ℕ) (χ : ℤ → ℤ) (d : ℕ) (h : ℤ) : ℤ :=
  χ ((r d).val + h) * patternDivisorSum c r (D h) h

/-- `eq:pisot-trace-filter`: the corresponding finite cutoff.
-/
def patternTruncatedCoefficient (c : ℕ → ℤ) (r : PositiveResidues)
    (χ : ℤ → ℤ) (d R : ℕ) (h : ℤ) : ℤ :=
  χ ((r d).val + h) * patternCutoff c r R h

/-- `eq:pisot-trace-filter`: the actual bilateral trace filter
at the fixed pattern and integer observation shift.
-/
def patternTraceFilter {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (c : ℕ → ℤ) (r : PositiveResidues) (D : ℤ → ℕ)
    (χ : ℤ → ℤ) (d : ℕ) (j : ℤ) : ℝ :=
  ∑' h : ℤ, traceKernel hβ (h + j) * (patternCoefficient c r D χ d h : ℝ)

/-- `eq:pisot-trace-filter`: the finite-cutoff pattern filter.
-/
def patternTruncatedTraceFilter {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (c : ℕ → ℤ) (r : PositiveResidues) (χ : ℤ → ℤ)
    (d R : ℕ) (j : ℤ) : ℝ :=
  ∑' h : ℤ, traceKernel hβ (h + j) *
    (patternTruncatedCoefficient c r χ d R h : ℝ)

/-- `eq:pisot-trace-filter`: every fixed coefficient stabilizes
after its common divisor bound is included.
-/
theorem patternTruncatedCoefficient_eventually_eq
    (c : ℕ → ℤ) (r : PositiveResidues) (D : ℤ → ℕ)
    (hD : ∀ h, 0 < D h)
    (hdiv : ∀ h a, patternDivides r a h → a ∣ D h)
    (χ : ℤ → ℤ) (d : ℕ) (h : ℤ) :
    ∀ᶠ R : ℕ in atTop,
      patternTruncatedCoefficient c r χ d R h = patternCoefficient c r D χ d h := by
  filter_upwards [eventually_ge_atTop (D h)] with R hR
  unfold patternTruncatedCoefficient patternCoefficient
  rw [patternCutoff_eq_divisorSum c r (hD h) hR h (hdiv h)]

/-- `eq:pisot-trace-filter`: the uniform fractional coefficient
bound depends on the integer divisor bound, not on the finite cutoff.
-/
theorem patternTruncatedCoefficient_moment_le
    (c : ℕ → ℤ) (r : PositiveResidues) (D : ℤ → ℕ)
    (hD : ∀ h, 0 < D h)
    (hdiv : ∀ h a, patternDivides r a h → a ∣ D h)
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 ≤ J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (d R : ℕ) (h : ℤ) {α t0 : ℝ} (hα : 0 ≤ α)
    (hmean : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c 0 n) ^ α) ≤ t0 * N) :
    |(patternTruncatedCoefficient c r χ d R h : ℝ)| ^ α ≤
      J ^ α * (t0 * (D h : ℝ)) := by
  have hpoint : (positiveDivisorTail c 0 (D h)) ^ α ≤ t0 * (D h : ℝ) := by
    apply (single_le_sum (fun n hn =>
      Real.rpow_nonneg (positiveDivisorTail_nonneg c 0 n) α)
      (show D h ∈ Icc 1 (D h) from mem_Icc.mpr ⟨hD h, le_rfl⟩)).trans
    exact hmean (D h)
  unfold patternTruncatedCoefficient
  rw [Int.cast_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul
    (Real.rpow_le_rpow (abs_nonneg _) (hχ _) hα)
    ((Real.rpow_le_rpow (abs_nonneg _)
      (abs_patternCutoff_le c r (hD h) R h (hdiv h)) hα).trans hpoint)
    (Real.rpow_nonneg (abs_nonneg _) α) (Real.rpow_nonneg hJ α)

/-- `eq:pisot-trace-filter`: fractional dominated convergence
gives convergence of the actual bilateral cutoff filters at a fixed pattern.
-/
theorem patternTruncatedTraceFilter_tendsto
    {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hα : 0 < α) (hα1 : α ≤ 1)
    (c : ℕ → ℤ) (r : PositiveResidues) (D : ℤ → ℕ)
    (hD : ∀ h, 0 < D h)
    (hdiv : ∀ h a, patternDivides r a h → a ∣ D h)
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 ≤ J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J)
    (d : ℕ) (j : ℤ) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hmean : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c 0 n) ^ α) ≤ t0 * N)
    (hkernel : Summable (fun h : ℤ => |traceKernel hβ (h+j)| ^ α * (D h : ℝ))) :
    Tendsto (fun R => patternTruncatedTraceFilter hβ c r χ d R j) atTop
      (𝓝 (patternTraceFilter hβ c r D χ d j)) := by
  let B : ℤ → ℝ := fun h =>
    (J ^ α * t0) * (|traceKernel hβ (h+j)| ^ α * (D h : ℝ))
  have hB0 (h : ℤ) : 0 ≤ B h := by dsimp [B]; positivity
  have hB : Summable B := hkernel.mul_left (J ^ α * t0)
  apply tendsto_tsum_of_dominated_fractional_int hα hα1 hB0 hB
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [patternTruncatedCoefficient_eventually_eq c r D hD hdiv χ d h]
      with R hR
    rw [hR]
  · intro R h
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact (mul_le_mul_of_nonneg_left
      (patternTruncatedCoefficient_moment_le c r D hD hdiv χ hJ hχ d R h hα.le hmean)
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by dsimp [B]; ring)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.patternTruncatedCoefficient_eventually_eq
#print axioms LambertDigits.Divisors.patternTruncatedCoefficient_moment_le
#print axioms LambertDigits.Divisors.patternTruncatedTraceFilter_tendsto

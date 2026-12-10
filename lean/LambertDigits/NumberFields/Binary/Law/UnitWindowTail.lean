import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Galois.SeriesRemainderAdapter
import LambertDigits.NumberFields.Binary.Law.CircleModel

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Binary
/-- the original conditional pair interface.
-/
theorem norm_normalized_sum_sub_le (q : ℕ) (M : Finset ℕ) (f g : ℕ → ℂ)
    {Y : ℝ} (hY : 0 < Y) :
    ‖(q : ℂ) / (Y : ℂ) * ∑ m ∈ M, f m - (q : ℂ) / (Y : ℂ) * ∑ m ∈ M, g m‖ ≤
      ((q : ℝ) / Y) * ∑ m ∈ M, ‖f m - g m‖ := by
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end LambertDigits.Binary
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)
/-- the original conditional pair interface.
-/
def capFourierTailBound (r : ℕ) (h : ℤ) (Y : ℝ) : ℝ :=
  2 * (phasePeriod r t : ℝ) * (2 * Real.pi * |(h : ℝ)|) *
    polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
      (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ ⌊6 * (r : ℝ) * Y⌋₊

/-- the original conditional pair interface.
-/
theorem capFourierTailBound_tendsto (r : ℕ) (hr : 0 < r) (h : ℤ) :
    Tendsto (d.capFourierTailBound r h) atTop (𝓝 0) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : Tendsto (fun Y : ℝ => ⌊6 * (r : ℝ) * Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 6 * (r : ℝ)))
  unfold capFourierTailBound
  simpa only [Function.comp_def, mul_zero] using
    ((polynomialSqrtTail_tendsto ((c ^ r : ℕ) : ℝ)
      (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊).comp hN).const_mul
        (2 * (phasePeriod r t : ℝ) * (2 * Real.pi * |(h : ℝ)|))

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

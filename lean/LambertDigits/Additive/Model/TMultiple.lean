import LambertDigits.Additive.Model.TMultipleElementary
import LambertDigits.Additive.Model.TDensity
import LambertDigits.Additive.Model.TMoments

/-! # Component 3 without a correlation assumption. -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem HT_first_moment_real {w : ℕ → ℕ} (hw : Class w) :
    Tendsto (fun x : ℝ => (∑ m ∈ Icc 1 ⌊x⌋₊, (HT w m : ℝ)) / x)
      atTop (𝓝 (7 / Real.pi ^ 2)) :=
  sum_HT_real_mean_tendsto hw Tcount_tendsto

theorem multiple_from_nonvalues {w : ℕ → ℕ} (hw : Class w) :
    multipleFromNonvalues w :=
  multiple_from_t_moments hw Tcount_tendsto (HT_second_moment_eventually hw)

#print axioms HT_first_moment_real
#print axioms multiple_from_nonvalues

end LambertDigits.Additive.Model

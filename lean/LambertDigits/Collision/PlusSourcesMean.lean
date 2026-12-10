import LambertDigits.Collision.LowFrequencyPlusDefinition
import LambertDigits.Collision.LowFrequencyModel
import LambertDigits.Collision.PoissonSymmetry

/-!
# Source and grid adapters for the reflected sign

The actual plus defect is `ω(n+b)−ω(n)+b`. On the same global good set,
the exact middle decomposition holds with the same remainder δ.
The profile grid sum at `J+b` follows by reflection from the already
established bound at `J−b`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def meanPlusDefect (X u : ℝ) (n b : ℕ) : ℝ :=
  (meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) + (b : ℝ)

theorem mean_difference_mean_eq_sources_mean_plus (X u : ℝ) (b : ℕ) (F : ℝ → ℂ) :
    meanDifferenceMean X u b (fun j => F ((j : ℝ) + b)) =
      sourcesMean u (fun n => F (meanPlusDefect X u n b)) := by
  unfold meanDifferenceMean sourcesMean meanPlusDefect
  simp only [Int.cast_sub, Int.cast_natCast]

theorem omega_plus_defect_cast (n b : ℕ) :
    (omegaPlusDefect n b : ℝ) =
      (LambertDigits.Arithmetic.Model.omega (n + b) : ℝ) - (LambertDigits.Arithmetic.Model.omega n : ℝ) + (b : ℝ) := by
  simp only [omegaPlusDefect, Int.cast_sub, Int.cast_add, Int.cast_natCast]

theorem omega_plus_defect_on_global_good {X u : ℝ} {n b : ℕ}
    (hn : globalGood X u n) (hb : b ≤ H X) :
    (omegaPlusDefect n b : ℝ) = meanPlusDefect X u n b + restDelta X u n b := by
  have hh := omega_difference_on_global_good hn hb
  rw [omega_plus_defect_cast]
  unfold meanPlusDefect
  linarith

theorem deep_plus_contribution_eq_sum_sources_mean (X u : ℝ) :
    deepPlusContribution X u = ∑ b ∈ Icc 1 (H X),
      sourcesMean u (fun n => kernel (L₀ X) (omegaPlusDefect n b : ℝ)) := by
  unfold deepPlusContribution sourcesMean LambertDigits.Arithmetic.Model.sample
  rw [← Finset.sum_div]
  ring

theorem gridProfile_nat_finset_sum_plus_le {L : ℝ} (hL : 1 ≤ L)
    (S : Finset ℕ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J : ℝ) + b)) ≤ 3 * L := by
  have hh := gridProfile_nat_finset_sum_le hL S (-J)
  have he (b : ℕ) : gridProfile L (((-J : ℤ) - (b : ℤ) : ℤ) : ℝ) =
      gridProfile L ((J : ℝ) + b) := by
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
    rw [show -(J : ℝ) - (b : ℝ) = -((J : ℝ) + b) by ring]
    simp only [gridProfile, inverseSquareProfile, abs_neg]
  simpa only [he] using hh

#print axioms omega_plus_defect_on_global_good
#print axioms gridProfile_nat_finset_sum_plus_le

end LambertDigits.Collision

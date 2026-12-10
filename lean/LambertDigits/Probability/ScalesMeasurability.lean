import LambertDigits.Probability.LogarithmicLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability and boundedness of the actual scale averages

No additional measurability assumption is needed for the countable
summand sequence. Natural floors and strong measurability of discrete
functions give the connection to the logarithmic good-scale theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open MeasureTheory Finset
namespace LambertDigits.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The natural floor is measurable as a monotone function. -/
theorem nat_floor_measurable : Measurable (Nat.floor : ℝ → ℕ) :=
  (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable

/-- Partial sums of an arbitrary sequence are strongly measurable. -/
theorem scales_prefix_strong_measurable (a : ℕ → E) :
    StronglyMeasurable (scalesPrefix a) := by
  exact (StronglyMeasurable.of_discrete (f := fun n : ℕ => ∑ m ∈ Ioc 0 n, a m)).comp_measurable
    nat_floor_measurable

/-- The actual scale statistic is strongly measurable also for Banach-space values. -/
theorem scales_mean_strong_measurable (a : ℕ → E) :
    StronglyMeasurable (scalesMean a) := by
  have hsum : StronglyMeasurable (scalesSum a) :=
    ((scales_prefix_strong_measurable a).comp_measurable
      (measurable_const.mul measurable_id)).sub (scales_prefix_strong_measurable a)
  exact measurable_inv.stronglyMeasurable.smul hsum

/-- An explicit sum bound for an arbitrary nonnegative summand bound. -/
theorem scales_sum_norm_bound (a : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m, ‖a m‖ ≤ B) {u : ℝ} (hu : 0 ≤ u) :
    ‖scalesSum a u‖ ≤ (u + 1) * B := by
  rw [scales_sum_eq_ioc a hu]
  calc
    _ ≤ ∑ m ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, ‖a m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, B := sum_le_sum (fun m _ => ha m)
    _ = ((⌊2 * u⌋₊ : ℝ) - ⌊u⌋₊) * B := by
      simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul]
      rw [Nat.cast_sub (Nat.floor_mono (by linarith : u ≤ 2 * u))]
    _ ≤ (u + 1) * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      have hhi := Nat.floor_le (by positivity : 0 ≤ 2 * u)
      have hlo := Nat.lt_floor_add_one u
      linarith

/-- Above scale one, all length-normalized averages are bounded by 2B. -/
theorem scales_mean_norm_bound (a : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m, ‖a m‖ ≤ B) {u : ℝ} (hu : 1 ≤ u) :
    ‖scalesMean a u‖ ≤ 2 * B := by
  have hu0 : 0 < u := by linarith
  rw [scalesMean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0]
  calc
    _ ≤ u⁻¹ * ((u + 1) * B) :=
      mul_le_mul_of_nonneg_left (scales_sum_norm_bound a hB ha hu0.le) (inv_nonneg.mpr hu0.le)
    _ = (1 + u⁻¹) * B := by field_simp
    _ ≤ 2 * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      have hi : u⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hu
      linarith

#print axioms scales_mean_strong_measurable
#print axioms scales_mean_norm_bound
end LambertDigits.Probability

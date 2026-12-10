import LambertDigits.Applications.Classical.QLogDefinitions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The original q-logarithm series is the plus Lambert series

For every real parameter with `1 < |q|`, the geometric double sum is
absolutely summable. Its rows give the original alternating Lambert terms;
its columns give the plus terms. The rearrangement and summability of both
actual series are proved; no normalization assumption is used.
-/

noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Classical

/-- Positive double indices are represented by `n+1` and `k+1`. -/
def qLogDoubleTerm (q : ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / q ^ ((n + 1) * (k + 1))

theorem qLogDoubleTerm_norm (q : ℝ) (n k : ℕ) :
    ‖qLogDoubleTerm q n k‖ = (|q|⁻¹) ^ ((n + 1) * (k + 1)) := by
  simp only [qLogDoubleTerm, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, Real.norm_eq_abs, one_div, inv_pow]

/-- Absolute convergence follows from the product of two geometric series. -/
theorem summable_norm_qLogDoubleTerm {q : ℝ} (hq : 1 < |q|) :
    Summable (fun p : ℕ × ℕ => ‖qLogDoubleTerm q p.1 p.2‖) := by
  have hr0 : 0 ≤ |q|⁻¹ := inv_nonneg.mpr (abs_nonneg q)
  have hr1 : |q|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hprod := hg.mul_of_nonneg hg (fun n => pow_nonneg hr0 n)
    (fun k => pow_nonneg hr0 k)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hprod
  intro p
  rw [qLogDoubleTerm_norm, ← pow_add]
  apply pow_le_pow_of_le_one hr0 hr1.le
  nlinarith [Nat.zero_le (p.1 * p.2)]

theorem summable_qLogDoubleTerm {q : ℝ} (hq : 1 < |q|) :
    Summable (Function.uncurry (qLogDoubleTerm q)) :=
  (summable_norm_qLogDoubleTerm hq).of_norm

private theorem qLog_abs_pow_gt_one {q : ℝ} (hq : 1 < |q|) (n : ℕ) :
    1 < |q ^ (n + 1)| := by
  simpa only [abs_pow] using one_lt_pow₀ hq (by omega : n + 1 ≠ 0)

theorem qLogDoubleTerm_row_sum {q : ℝ} (hq : 1 < |q|) (n : ℕ) :
    (∑' k : ℕ, qLogDoubleTerm q n k) =
      (-1 : ℝ) ^ n / (q ^ (n + 1) - 1) := by
  let z := q ^ (n + 1)
  have hzabs : 1 < |z| := qLog_abs_pow_gt_one hq n
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hzabs
  have hz1 : z ≠ 1 := by intro h; simpa [h] using hzabs
  have hi : ‖z⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ hzabs
  have hden : 1 - z⁻¹ ≠ 0 := by
    intro h
    have he : z⁻¹ = 1 := by linarith
    simpa [he] using hi
  have hterm (k : ℕ) : qLogDoubleTerm q n k =
      ((-1 : ℝ) ^ n * z⁻¹) * (z⁻¹) ^ k := by
    dsimp [qLogDoubleTerm, z]
    rw [pow_mul, div_eq_mul_inv, ← inv_pow, pow_succ ((q ^ (n + 1))⁻¹) k]
    ring
  calc
    _ = ((-1 : ℝ) ^ n * z⁻¹) * (1 - z⁻¹)⁻¹ := by
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hi]
    _ = (-1 : ℝ) ^ n / (z - 1) := by
      field_simp [hz0, sub_ne_zero.mpr hz1, hden]
      <;> ring

theorem qLogDoubleTerm_column_sum {q : ℝ} (hq : 1 < |q|) (k : ℕ) :
    (∑' n : ℕ, qLogDoubleTerm q n k) = 1 / (q ^ (k + 1) + 1) := by
  let z := q ^ (k + 1)
  have hzabs : 1 < |z| := qLog_abs_pow_gt_one hq k
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hzabs
  have hzneg : z + 1 ≠ 0 := by
    intro h
    have he : z = -1 := by linarith
    simpa [he] using hzabs
  have hi : ‖-z⁻¹‖ < 1 := by
    rw [norm_neg, norm_inv, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ hzabs
  have hden : 1 + z⁻¹ ≠ 0 := by
    intro h
    have he : z⁻¹ = -1 := by linarith
    simpa [he] using hi
  have hterm (n : ℕ) : qLogDoubleTerm q n k = z⁻¹ * (-z⁻¹) ^ n := by
    dsimp [qLogDoubleTerm, z]
    rw [Nat.mul_comm (n + 1) (k + 1), pow_mul, div_eq_mul_inv, ← inv_pow,
      pow_succ ((q ^ (k + 1))⁻¹) n]
    rw [neg_eq_neg_one_mul ((q ^ (k + 1))⁻¹), mul_pow]
    ring
  calc
    _ = z⁻¹ * (1 - (-z⁻¹))⁻¹ := by
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hi]
    _ = 1 / (z + 1) := by
      simp only [sub_neg_eq_add]
      field_simp [hz0, hzneg, hden]
      <;> ring

/-- The original alternating Lambert series is genuinely summable. -/
theorem summable_qLogTwo_terms {q : ℝ} (hq : 1 < |q|) :
    Summable (fun n : ℕ+ =>
      (-1 : ℝ) ^ ((n : ℕ) - 1) / (q ^ (n : ℕ) - 1)) := by
  rw [summable_pnat_iff_summable_succ
    (f := fun n : ℕ => (-1 : ℝ) ^ (n - 1) / (q ^ n - 1))]
  have h := (summable_qLogDoubleTerm hq).prod
  simp only [Function.uncurry_apply_pair, qLogDoubleTerm_row_sum hq] at h
  simpa only [Nat.add_sub_cancel] using h

/-- The literal plus Lambert series is genuinely summable. -/
theorem summable_plusLambertValueAt_terms {q : ℝ} (hq : 1 < |q|) :
    Summable (fun n : ℕ+ => 1 / (q ^ (n : ℕ) + 1)) := by
  rw [summable_pnat_iff_summable_succ (f := fun n : ℕ => 1 / (q ^ n + 1))]
  have h := (summable_qLogDoubleTerm hq).prod_symm.prod
  simpa only [Function.uncurry_apply_pair, Prod.swap_prod_mk,
    qLogDoubleTerm_column_sum hq] using h

/-- Fubini identifies the paper's original q-logarithm with the plus series. -/
theorem qLogTwo_eq_plusLambertValueAt_of_one_lt_abs {q : ℝ} (hq : 1 < |q|) :
    qLogTwo q = plusLambertValueAt q := by
  unfold qLogTwo plusLambertValueAt
  rw [tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (-1 : ℝ) ^ (n - 1) / (q ^ n - 1)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (q ^ n + 1))]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑' n : ℕ, ∑' k : ℕ, qLogDoubleTerm q n k := by
      apply tsum_congr
      intro n
      exact (qLogDoubleTerm_row_sum hq n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, qLogDoubleTerm q n k :=
      (summable_qLogDoubleTerm hq).tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro k
      exact qLogDoubleTerm_column_sum hq k

/-- In particular this applies to every integer base `q = ±B`, `B ≥ 2`. -/
theorem qLogTwo_eq_plusLambertValueAt {q : ℝ} (hq : 2 ≤ |q|) :
    qLogTwo q = plusLambertValueAt q :=
  qLogTwo_eq_plusLambertValueAt_of_one_lt_abs (lt_of_lt_of_le (by norm_num) hq)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.summable_norm_qLogDoubleTerm
#print axioms LambertDigits.Applications.Classical.qLogTwo_eq_plusLambertValueAt_of_one_lt_abs
#print axioms LambertDigits.Applications.Classical.qLogTwo_eq_plusLambertValueAt

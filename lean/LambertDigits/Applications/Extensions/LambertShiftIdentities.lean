

import LambertDigits.Applications.Extensions.LambertCombinations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Finset
open scoped BigOperators
namespace LambertDigits.Applications.Extensions

open LambertDigits.Applications.Classical

private def shiftedLambertTerm (q : ℝ) (r : ℕ) (n : ℕ+) : ℝ :=
  ((q ^ r)⁻¹) ^ (n : ℕ) / (q ^ (n : ℕ) - 1)

private def alternatingShiftedLambertTerm (q : ℝ) (r : ℕ) (n : ℕ+) : ℝ :=
  (-1 : ℝ) ^ ((n : ℕ) - 1) * shiftedLambertTerm q r n

private theorem shiftBaseNonzero {q : ℝ} (hq : 1 < |q|) : q ≠ 0 := by
  intro h
  norm_num [h] at hq

private theorem shiftPowerAbsGtOne {q : ℝ} (hq : 1 < |q|)
    {j : ℕ} (hj : 0 < j) : 1 < |q ^ j| := by
  simpa only [abs_pow] using one_lt_pow₀ hq (Nat.ne_of_gt hj)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), absolute
summability of the actual signed EB series before any subtraction. -/
theorem signedErdosBorweinSummable {q : ℝ} (hq : 1 < |q|) :
    Summable (fun n : ℕ+ => (1 : ℝ) / (q ^ (n : ℕ) - 1)) := by
  apply Summable.of_norm
  simpa only [norm_div, norm_pow, norm_neg, norm_one, one_pow] using
    (summable_qLogTwo_terms hq).norm

private theorem shiftedLambertTermSummable {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    Summable (shiftedLambertTerm q r) := by
  apply (signedErdosBorweinSummable hq).norm.of_norm_bounded
  intro n
  have hi : ‖(q ^ r)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, Real.norm_eq_abs]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  calc
    ‖shiftedLambertTerm q r n‖ =
        ‖(q ^ r)⁻¹‖ ^ (n : ℕ) / ‖q ^ (n : ℕ) - 1‖ := by
      simp only [shiftedLambertTerm, norm_div, norm_pow]
    _ ≤ 1 / ‖q ^ (n : ℕ) - 1‖ :=
      div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hi) (norm_nonneg _)
    _ = ‖(1 : ℝ) / (q ^ (n : ℕ) - 1)‖ := by simp

private theorem alternatingShiftedLambertTermSummable {q : ℝ}
    (hq : 1 < |q|) (r : ℕ) :
    Summable (alternatingShiftedLambertTerm q r) := by
  apply (shiftedLambertTermSummable hq r).norm.of_norm_bounded
  intro n
  simp only [alternatingShiftedLambertTerm, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, le_refl]

private theorem qLogarithmMinusShiftTerm (q : ℝ) (r : ℕ) (n : ℕ+) :
    (-1 : ℝ) ^ ((n : ℕ) - 1) *
        ((1 - (q ^ r)⁻¹) - 1) ^ (n : ℕ) / (q ^ (n : ℕ) - 1) =
      -shiftedLambertTerm q r n := by
  have hn := n.pos
  have hsign : (-1 : ℝ) ^ ((n : ℕ) - 1) * (-1 : ℝ) ^ (n : ℕ) = -1 := by
    rw [← pow_add]
    have he : (n : ℕ) - 1 + (n : ℕ) = 2 * ((n : ℕ) - 1) + 1 := by omega
    rw [he, pow_succ, pow_mul]
    norm_num
  have harg : (1 - (q ^ r)⁻¹) - 1 = -(q ^ r)⁻¹ := by ring
  dsimp [shiftedLambertTerm]
  rw [harg, neg_pow ((q ^ r)⁻¹) (n : ℕ), ← mul_assoc, hsign]
  ring

private theorem qLogarithmPlusShiftTerm (q : ℝ) (r : ℕ) (n : ℕ+) :
    (-1 : ℝ) ^ ((n : ℕ) - 1) *
        ((1 + (q ^ r)⁻¹) - 1) ^ (n : ℕ) / (q ^ (n : ℕ) - 1) =
      alternatingShiftedLambertTerm q r n := by
  have harg : (1 + (q ^ r)⁻¹) - 1 = (q ^ r)⁻¹ := by ring
  rw [harg]
  dsimp [alternatingShiftedLambertTerm, shiftedLambertTerm]
  ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), convergence
at the actual argument 1-q^(-r), including r=0 and q<0. -/
theorem qLogarithmMinusShiftSummable {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    Summable (fun n : ℕ+ => (-1 : ℝ) ^ ((n : ℕ) - 1) *
      ((1 - (q ^ r)⁻¹) - 1) ^ (n : ℕ) / (q ^ (n : ℕ) - 1)) := by
  apply (shiftedLambertTermSummable hq r).neg.congr
  intro n
  exact (qLogarithmMinusShiftTerm q r n).symm

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), convergence
at the actual argument 1+q^(-r), including r=0 and q<0. -/
theorem qLogarithmPlusShiftSummable {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    Summable (fun n : ℕ+ => (-1 : ℝ) ^ ((n : ℕ) - 1) *
      ((1 + (q ^ r)⁻¹) - 1) ^ (n : ℕ) / (q ^ (n : ℕ) - 1)) := by
  apply (alternatingShiftedLambertTermSummable hq r).congr
  intro n
  exact (qLogarithmPlusShiftTerm q r n).symm

private theorem inversePositivePowerSum {z : ℝ} (hz : 1 < |z|) :
    (∑' n : ℕ+, (z⁻¹) ^ (n : ℕ)) = 1 / (z - 1) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (z⁻¹) ^ n)]
  simpa [qLogDoubleTerm, one_div, inv_pow] using qLogDoubleTerm_row_sum hz 0

private theorem alternatingInversePositivePowerSum {z : ℝ} (hz : 1 < |z|) :
    (∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) * (z⁻¹) ^ (n : ℕ)) =
      1 / (z + 1) := by
  rw [tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (-1 : ℝ) ^ (n - 1) * (z⁻¹) ^ n)]
  simpa [qLogDoubleTerm, div_eq_mul_inv, inv_pow] using
    qLogDoubleTerm_column_sum hz 0

private theorem inversePowerDifference (z : ℝ) (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) (r : ℕ) :
    (z⁻¹) ^ r / (z - 1) - (z⁻¹) ^ (r + 1) / (z - 1) =
      (z⁻¹) ^ (r + 1) := by
  rw [pow_succ]
  field_simp [hz0, sub_ne_zero.mpr hz1]
  <;> ring

private theorem shiftedLambertTermDifference {q : ℝ} (hq : 1 < |q|)
    (r : ℕ) (n : ℕ+) :
    shiftedLambertTerm q r n - shiftedLambertTerm q (r + 1) n =
      ((q ^ (r + 1))⁻¹) ^ (n : ℕ) := by
  have hz0 : q ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (shiftBaseNonzero hq)
  have hz1 : q ^ (n : ℕ) ≠ 1 := by
    intro h
    have hh := shiftPowerAbsGtOne hq n.pos
    simpa [h] using hh
  convert inversePowerDifference (q ^ (n : ℕ)) hz0 hz1 r using 1 <;>
    simp only [shiftedLambertTerm, inv_pow, ← pow_mul, Nat.mul_comm]

private theorem alternatingShiftedLambertTermDifference {q : ℝ}
    (hq : 1 < |q|) (r : ℕ) (n : ℕ+) :
    alternatingShiftedLambertTerm q r n -
        alternatingShiftedLambertTerm q (r + 1) n =
      (-1 : ℝ) ^ ((n : ℕ) - 1) * ((q ^ (r + 1))⁻¹) ^ (n : ℕ) := by
  dsimp [alternatingShiftedLambertTerm]
  rw [← mul_sub, shiftedLambertTermDifference hq r n]

private theorem shiftedLambertSumDifference {q : ℝ} (hq : 1 < |q|)
    (r : ℕ) :
    (∑' n : ℕ+, shiftedLambertTerm q r n) -
        (∑' n : ℕ+, shiftedLambertTerm q (r + 1) n) =
      1 / (q ^ (r + 1) - 1) := by
  rw [← (shiftedLambertTermSummable hq r).tsum_sub
    (shiftedLambertTermSummable hq (r + 1))]
  simp_rw [shiftedLambertTermDifference hq r]
  exact inversePositivePowerSum (shiftPowerAbsGtOne hq (Nat.succ_pos r))

private theorem alternatingShiftedLambertSumDifference {q : ℝ}
    (hq : 1 < |q|) (r : ℕ) :
    (∑' n : ℕ+, alternatingShiftedLambertTerm q r n) -
        (∑' n : ℕ+, alternatingShiftedLambertTerm q (r + 1) n) =
      1 / (q ^ (r + 1) + 1) := by
  rw [← (alternatingShiftedLambertTermSummable hq r).tsum_sub
    (alternatingShiftedLambertTermSummable hq (r + 1))]
  simp_rw [alternatingShiftedLambertTermDifference hq r]
  exact alternatingInversePositivePowerSum (shiftPowerAbsGtOne hq (Nat.succ_pos r))

private theorem shiftedLambertTailIdentity {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    (∑' n : ℕ+, shiftedLambertTerm q r n) =
      signedErdosBorwein q - ∑ j ∈ Icc 1 r, 1 / (q ^ j - 1) := by
  induction r with
  | zero => simp [shiftedLambertTerm, signedErdosBorwein]
  | succ r ih =>
    have hd := shiftedLambertSumDifference hq r
    rw [ih] at hd
    rw [sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
    linarith

private theorem alternatingShiftedLambertTailIdentity {q : ℝ}
    (hq : 1 < |q|) (r : ℕ) :
    (∑' n : ℕ+, alternatingShiftedLambertTerm q r n) =
      qLogTwo q - ∑ j ∈ Icc 1 r, 1 / (q ^ j + 1) := by
  induction r with
  | zero =>
    simp [alternatingShiftedLambertTerm, shiftedLambertTerm, qLogTwo, div_eq_mul_inv]
  | succ r ih =>
    have hd := alternatingShiftedLambertSumDifference hq r
    rw [ih] at hd
    rw [sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
    linarith

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact
first shifted q-log identity, for both signs of q and every r≥0. -/
theorem qLogarithmMinusShiftIdentity {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    qLogarithm q (1 - (q ^ r)⁻¹) =
      -signedErdosBorwein q + ∑ j ∈ Icc 1 r, 1 / (q ^ j - 1) := by
  calc
    qLogarithm q (1 - (q ^ r)⁻¹) =
        ∑' n : ℕ+, -shiftedLambertTerm q r n := by
      unfold qLogarithm
      apply tsum_congr
      exact qLogarithmMinusShiftTerm q r
    _ = -(∑' n : ℕ+, shiftedLambertTerm q r n) := tsum_neg
    _ = _ := by rw [shiftedLambertTailIdentity hq r]; ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact
second shifted q-log identity, for both signs of q and every r≥0. -/
theorem qLogarithmPlusShiftIdentity {q : ℝ} (hq : 1 < |q|) (r : ℕ) :
    qLogarithm q (1 + (q ^ r)⁻¹) =
      qLogarithm q 2 - ∑ j ∈ Icc 1 r, 1 / (q ^ j + 1) := by
  calc
    qLogarithm q (1 + (q ^ r)⁻¹) =
        ∑' n : ℕ+, alternatingShiftedLambertTerm q r n := by
      unfold qLogarithm
      apply tsum_congr
      exact qLogarithmPlusShiftTerm q r
    _ = qLogTwo q - ∑ j ∈ Icc 1 r, 1 / (q ^ j + 1) :=
      alternatingShiftedLambertTailIdentity hq r
    _ = _ := by rw [qLogarithmTwo]

private theorem cschLambertTermIdentity {B : ℝ} (hB : 1 < B) (n : ℕ+) :
    (Real.sinh ((n : ℕ) * Real.log B))⁻¹ =
      1 / (B ^ (n : ℕ) - 1) + 1 / (B ^ (n : ℕ) + 1) := by
  have hB0 : 0 < B := lt_trans (by norm_num) hB
  have hx : 1 < B ^ (n : ℕ) := one_lt_pow₀ hB (Nat.ne_of_gt n.pos)
  have hx0 : B ^ (n : ℕ) ≠ 0 := ne_of_gt (pow_pos hB0 _)
  have hm : B ^ (n : ℕ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  have hp : B ^ (n : ℕ) + 1 ≠ 0 := by linarith
  have hi : (B ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hd : B ^ (n : ℕ) - (B ^ (n : ℕ))⁻¹ ≠ 0 := by linarith
  rw [← Real.log_pow B (n : ℕ), Real.sinh_log (pow_pos hB0 _)]
  generalize B ^ (n : ℕ) = z at hx hx0 hm hp hi hd ⊢
  have hzsq : z ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hx0, hm, hp, hd, hzsq]
  <;> ring

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), convergence
of the actual hyperbolic-cosecant series for every real B>1. -/
theorem cschLambertSummable {B : ℝ} (hB : 1 < B) :
    Summable (fun n : ℕ+ => (Real.sinh ((n : ℕ) * Real.log B))⁻¹) := by
  have hBabs : 1 < |B| := by
    simpa only [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1) hB)] using hB
  apply ((signedErdosBorweinSummable hBabs).add
    (summable_plusLambertValueAt_terms hBabs)).congr
  intro n
  exact (cschLambertTermIdentity hB n).symm

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact
hyperbolic-cosecant identity, retaining all positive indices. -/
theorem cschLambertIdentity {B : ℝ} (hB : 1 < B) :
    (∑' n : ℕ+, (Real.sinh ((n : ℕ) * Real.log B))⁻¹) =
      signedErdosBorwein B + qLogarithm B 2 := by
  have hBabs : 1 < |B| := by
    simpa only [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 1) hB)] using hB
  calc
    _ = ∑' n : ℕ+, (1 / (B ^ (n : ℕ) - 1) + 1 / (B ^ (n : ℕ) + 1)) := by
      apply tsum_congr
      exact cschLambertTermIdentity hB
    _ = signedErdosBorwein B + plusLambertValueAt B :=
      (signedErdosBorweinSummable hBabs).tsum_add
        (summable_plusLambertValueAt_terms hBabs)
    _ = _ := by
      rw [qLogarithmTwo, qLogTwo_eq_plusLambertValueAt_of_one_lt_abs hBabs]

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.signedErdosBorweinSummable
#print axioms LambertDigits.Applications.Extensions.qLogarithmMinusShiftSummable
#print axioms LambertDigits.Applications.Extensions.qLogarithmPlusShiftSummable
#print axioms LambertDigits.Applications.Extensions.qLogarithmMinusShiftIdentity
#print axioms LambertDigits.Applications.Extensions.qLogarithmPlusShiftIdentity
#print axioms LambertDigits.Applications.Extensions.cschLambertSummable
#print axioms LambertDigits.Applications.Extensions.cschLambertIdentity

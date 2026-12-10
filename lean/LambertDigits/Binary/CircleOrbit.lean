import LambertDigits.Digits.Laws.Phases
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The circle orbit estimate of Section

An integral denominator exponent and a power bound for the numerator give
the estimate directly. Taking an integral upper bound for the logarithm
recovers the displayed estimate in the paper. The power formulation also
keeps the later uniform type-height estimates elementary.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace LambertDigits.Binary

def circleOrbitNorm (B : ℕ) (w : ℝ) (j : ℤ) : ℝ :=
  ‖(((B : ℝ) ^ j * w : ℝ) : UnitAddCircle)‖

theorem circle_norm_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x))

theorem circle_norm_le_one (x : UnitAddCircle) : ‖x‖ ≤ 1 := by
  have h := AddCircle.norm_le_half_period (1 : ℝ) (x := x) (by norm_num)
  norm_num at h
  linarith

theorem circle_intCast_eq_zero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
  exact ⟨k, by simp⟩

theorem circleOrbitNorm_nat_zero {B : ℕ} {w : ℝ} {b n : ℕ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) (hn : b ≤ n) :
    circleOrbitNorm B w n = 0 := by
  obtain ⟨k, hk⟩ := hb
  have heq : (B : ℝ) ^ n * w = ((B : ℤ) ^ (n - b) * k : ℤ) := by
    calc
      _ = (B : ℝ) ^ (n - b) * ((B : ℝ) ^ b * w) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
      _ = _ := by rw [hk]; push_cast; rfl
  simp only [circleOrbitNorm, zpow_natCast, heq, circle_intCast_eq_zero, norm_zero]

theorem circleOrbitNorm_nat_summable {B : ℕ} {w : ℝ} {b : ℕ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) :
    Summable (fun n : ℕ => circleOrbitNorm B w n) := by
  apply summable_of_ne_finset_zero (s := range b)
  intro n hn
  exact circleOrbitNorm_nat_zero hb (by simpa only [mem_range, not_lt] using hn)

theorem circleOrbitNorm_nat_tsum_le {B : ℕ} {w : ℝ} {b : ℕ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) :
    (∑' n : ℕ, circleOrbitNorm B w n) ≤ b := by
  rw [tsum_eq_sum (s := range b) (fun n hn => circleOrbitNorm_nat_zero hb
    (by simpa only [mem_range, not_lt] using hn))]
  calc
    _ ≤ ∑ _n ∈ range b, (1 : ℝ) := sum_le_sum (fun n hn => circle_norm_le_one _)
    _ = _ := by simp

theorem circleOrbitNorm_neg_le_geometric {B M : ℕ} (hB : 2 ≤ B)
    {w : ℝ} (hw : |w| ≤ (B : ℝ) ^ M) (n : ℕ) :
    circleOrbitNorm B w (-((n + M : ℕ) + 1 : ℤ)) ≤
      ((B : ℝ)⁻¹) ^ (n + 1) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  calc
    _ ≤ |(B : ℝ) ^ (-((n + M : ℕ) + 1 : ℤ)) * w| := circle_norm_le_abs _
    _ = |w| / (B : ℝ) ^ (n + M + 1) := by
      rw [zpow_neg, show ((n + M : ℕ) + 1 : ℤ) = ((n + M + 1 : ℕ) : ℤ) by omega,
        zpow_natCast, abs_mul, abs_inv, abs_pow, abs_of_pos hBr]
      ring
    _ ≤ (B : ℝ) ^ M / (B : ℝ) ^ (n + M + 1) :=
      div_le_div_of_nonneg_right hw (by positivity)
    _ = _ := by
      rw [show n + M + 1 = M + (n + 1) by omega, pow_add, inv_pow]
      field_simp

theorem circleOrbitNorm_neg_summable {B M : ℕ} (hB : 2 ≤ B)
    {w : ℝ} (hw : |w| ≤ (B : ℝ) ^ M) :
    Summable (fun n : ℕ => circleOrbitNorm B w (-((n : ℤ) + 1))) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hgeom : Summable (fun n : ℕ => ((B : ℝ)⁻¹) ^ (n + 1)) := by
    exact ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hBr))).comp_injective (fun a b h => by omega)
  have htail : Summable (fun n : ℕ =>
      circleOrbitNorm B w (-(((n + M : ℕ) : ℤ) + 1))) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => circleOrbitNorm_neg_le_geometric hB hw n) hgeom
  exact (summable_nat_add_iff M).mp htail

theorem circleOrbitNorm_neg_tsum_le {B M : ℕ} (hB : 2 ≤ B)
    {w : ℝ} (hw : |w| ≤ (B : ℝ) ^ M) :
    (∑' n : ℕ, circleOrbitNorm B w (-((n : ℤ) + 1))) ≤ M + 1 := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hgeom : Summable (fun n : ℕ => ((B : ℝ)⁻¹) ^ (n + 1)) := by
    exact ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hBr))).comp_injective (fun a b h => by omega)
  have hs := circleOrbitNorm_neg_summable hB hw
  rw [← hs.sum_add_tsum_nat_add M]
  have hhead : (∑ n ∈ range M, circleOrbitNorm B w (-((n : ℤ) + 1))) ≤ M := by
    calc
      _ ≤ ∑ _n ∈ range M, (1 : ℝ) := sum_le_sum (fun n hn => circle_norm_le_one _)
      _ = _ := by simp
  have htail : (∑' n : ℕ, circleOrbitNorm B w (-(((n + M : ℕ) : ℤ) + 1))) ≤ 1 := by
    calc
      _ ≤ ∑' n : ℕ, ((B : ℝ)⁻¹) ^ (n + 1) :=
        (summable_nat_add_iff M).mpr hs |>.tsum_le_tsum
          (fun n => circleOrbitNorm_neg_le_geometric hB hw n) hgeom
      _ = (B : ℝ)⁻¹ / (1 - (B : ℝ)⁻¹) := by
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hBr)]
        ring
      _ ≤ 1 := by
        have hi : (B : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa only [one_div] using one_div_le_one_div_of_le
            (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hB : (2 : ℝ) ≤ B)
        apply (div_le_iff₀ (by have := inv_lt_one_of_one_lt₀ hBr; linarith)).mpr
        linarith
  exact add_le_add hhead htail

/-- The full bilateral orbit is summable, including its eventually integral
positive columns and its geometric negative tail. -/
theorem circleOrbitNorm_summable {B b M : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) (hw : |w| ≤ (B : ℝ) ^ M) :
    Summable (circleOrbitNorm B w) :=
  (circleOrbitNorm_nat_summable hb).of_nat_of_neg_add_one
    (circleOrbitNorm_neg_summable hB hw)

theorem circleOrbitNorm_tsum_le {B b M : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) (hw : |w| ≤ (B : ℝ) ^ M) :
    (∑' j : ℤ, circleOrbitNorm B w j) ≤ (b : ℝ) + M + 1 := by
  rw [tsum_of_nat_of_neg_add_one (circleOrbitNorm_nat_summable hb)
    (circleOrbitNorm_neg_summable hB hw)]
  have hp := circleOrbitNorm_nat_tsum_le hb
  have hn := circleOrbitNorm_neg_tsum_le hB hw
  linarith

/-- Integer characters are Lipschitz in the circle norm, including across
the representative discontinuity. -/
theorem norm_phaseChar_int_mul_sub_one_le_circle (h : ℤ) (x : ℝ) :
    ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * x) - 1‖ ≤
      (2 * Real.pi * |(h : ℝ)|) * ‖(x : UnitAddCircle)‖ := by
  have hshift : LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * x) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (x - round x)) := by
    have heq : (h : ℝ) * x = (h : ℝ) * (x - round x) +
        ((h * round x : ℤ) : ℝ) := by push_cast; ring
    rw [heq, LambertDigits.Digits.Laws.phaseChar_add, LambertDigits.Digits.Laws.phaseChar_intCast, mul_one]
  rw [hshift, UnitAddCircle.norm_eq]
  have hh := LambertDigits.Digits.Laws.norm_phaseChar_sub_le ((h : ℝ) * (x - round x)) 0
  simpa only [LambertDigits.Digits.Laws.phaseChar_zero, sub_zero, abs_mul, mul_assoc] using hh

/-- The Fourier orbit series is absolutely summable under the same two
elementary bounds. This does not require a real first moment of the marks. -/
theorem phaseChar_orbit_summable {B b M : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) (hw : |w| ≤ (B : ℝ) ^ M) (h : ℤ) :
    Summable (fun j : ℤ => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ j * w)) - 1) := by
  apply ((circleOrbitNorm_summable hB hb hw).mul_left
    (2 * Real.pi * |(h : ℝ)|)).of_norm_bounded
  intro j
  exact norm_phaseChar_int_mul_sub_one_le_circle h _

theorem phaseChar_orbit_norm_tsum_le {B b M : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) (hw : |w| ≤ (B : ℝ) ^ M) (h : ℤ) :
    (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ j * w)) - 1‖) ≤
      (2 * Real.pi * |(h : ℝ)|) * ((b : ℝ) + M + 1) := by
  have hnorm : Summable (fun j : ℤ =>
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((B : ℝ) ^ j * w)) - 1‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => norm_phaseChar_int_mul_sub_one_le_circle h _)
      ((circleOrbitNorm_summable hB hb hw).mul_left _)
  calc
    _ ≤ ∑' j : ℤ, (2 * Real.pi * |(h : ℝ)|) * circleOrbitNorm B w j :=
      hnorm.tsum_le_tsum
        (fun j => norm_phaseChar_int_mul_sub_one_le_circle h _)
        ((circleOrbitNorm_summable hB hb hw).mul_left _)
    _ = (2 * Real.pi * |(h : ℝ)|) * ∑' j : ℤ, circleOrbitNorm B w j := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (circleOrbitNorm_tsum_le hB hb hw) (by positivity)

#print axioms circleOrbitNorm_summable
#print axioms circleOrbitNorm_tsum_le
#print axioms phaseChar_orbit_summable
#print axioms phaseChar_orbit_norm_tsum_le

end LambertDigits.Binary

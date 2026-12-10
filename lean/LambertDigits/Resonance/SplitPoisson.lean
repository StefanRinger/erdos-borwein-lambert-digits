import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonMaximum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt

/-! # A Poisson split at fixed total

The mass on each fibre is binomial. Its second moment controls the loss
when only a central interval is retained.
-/

noncomputable section

open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

/-- Conditional mass of the first count on the fibre of total `z`. -/
def mass (p : ℝ) (z x : ℕ) : ℝ :=
  p ^ x * (1 - p) ^ (z - x) * z.choose x

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z x : ℕ) :
    0 ≤ mass p z x := by
  have hq := sub_nonneg.mpr hp'
  unfold mass
  positivity

theorem sum_mass (p : ℝ) (z : ℕ) :
    ∑ x ∈ range (z + 1), mass p z x = 1 := by
  unfold mass
  rw [← add_pow, add_sub_cancel, one_pow]

/-- The product of the two Poisson masses factors as the mass of the
total times the conditional binomial mass. -/
theorem joint_eq {a b : ℝ} (hab : 0 < a + b) {x z : ℕ} (hx : x ≤ z) :
    poissonWeight a x * poissonWeight b (z - x) =
      poissonWeight (a + b) z * mass (a / (a + b)) z x := by
  have hf : (z.factorial : ℝ) =
      (z.choose x : ℝ) * x.factorial * (z - x).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hx).symm
  have hp : (a + b) ^ z = (a + b) ^ x * (a + b) ^ (z - x) := by
    rw [← pow_add, Nat.add_sub_of_le hx]
  have hq : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have hx0 : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast x.factorial_ne_zero
  have hy0 : ((z - x).factorial : ℝ) ≠ 0 := by exact_mod_cast (z - x).factorial_ne_zero
  have hz0 : (z.factorial : ℝ) ≠ 0 := by exact_mod_cast z.factorial_ne_zero
  unfold poissonWeight mass
  rw [neg_add, Real.exp_add, hq, div_pow, div_pow, hp]
  field_simp
  rw [hf]
  ring

theorem mass_succ (p : ℝ) (z x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * mass p (z + 1) (x + 1) =
      ((z + 1 : ℕ) : ℝ) * p * mass p z x := by
  have h : (((z + 1).choose (x + 1) : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) =
      ((z + 1 : ℕ) : ℝ) * (z.choose x : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq z x).symm
  unfold mass
  rw [Nat.add_sub_add_right, pow_succ]
  linear_combination (p ^ x * p * (1 - p) ^ (z - x)) * h

theorem first_moment_succ (p : ℝ) (z : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ range (z + 1 + 1), g x * (x * mass p (z + 1) x) =
      ((z + 1 : ℕ) : ℝ) * p * ∑ x ∈ range (z + 1), g (x + 1) * mass p z x := by
  rw [sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mass_succ]
  ring

theorem first_moment (p : ℝ) (z : ℕ) :
    ∑ x ∈ range (z + 1), x * mass p z x = z * p := by
  cases z with
  | zero => simp
  | succ z =>
    simpa only [one_mul, sum_mass, mul_one] using first_moment_succ p z (fun _ => 1)

theorem factorial_moment (p : ℝ) (z : ℕ) :
    ∑ x ∈ range (z + 1), ((x : ℝ) - 1) * (x * mass p z x) =
      z * p * ((z - 1 : ℝ) * p) := by
  cases z with
  | zero => simp
  | succ z =>
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, first_moment] using
      first_moment_succ p z (fun x => (x : ℝ) - 1)

/-- Exact conditional variance. -/
theorem variance (p : ℝ) (z : ℕ) :
    ∑ x ∈ range (z + 1), ((x : ℝ) - z * p) ^ 2 * mass p z x = z * p * (1 - p) := by
  calc
    _ = ∑ x ∈ range (z + 1), (((x : ℝ) - 1) * (x * mass p z x) +
        (1 - 2 * z * p) * (x * mass p z x) + (z * p) ^ 2 * mass p z x) := by
          apply sum_congr rfl
          intro x _
          ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, factorial_moment,
        first_moment, sum_mass]
      ring

/-- The conditional variance is bounded by twice the smaller mean
on the central range of the total. -/
theorem central_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 16 ≤ a + b) {z : ℕ}
    (hz : |(z : ℝ) - (a + b)| ≤ 4 * Real.sqrt (a + b)) :
    ∑ x ∈ range (z + 1), ((x : ℝ) - z * (a / (a + b))) ^ 2 *
      mass (a / (a + b)) z x ≤ 2 * min a b := by
  have hs : 0 < a + b := add_pos ha hb
  have hroot : 4 * Real.sqrt (a + b) ≤ a + b := by
    have hsq := Real.sq_sqrt hs.le
    have hr := Real.sqrt_nonneg (a + b)
    have h4 : 4 ≤ Real.sqrt (a + b) := by nlinarith
    nlinarith
  have hz' : (z : ℝ) ≤ 2 * (a + b) := by linarith [(abs_le.mp hz).2]
  have hp : a / (a + b) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hq := sub_nonneg.mpr hp
  rw [variance]
  calc
    _ ≤ 2 * (a + b) * (a / (a + b)) * (1 - a / (a + b)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz' (by positivity)) hq
    _ = 2 * (a * b / (a + b)) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact le_min ((div_le_iff₀ hs).mpr (by nlinarith [sq_nonneg a]))
        ((div_le_iff₀ hs).mpr (by nlinarith [sq_nonneg b]))

/-- The admissible part of the fibre. -/
def window (p m L : ℝ) (z : ℕ) : Finset ℕ :=
  (range (z + 1)).filter fun x => |(x : ℝ) - z * p| ≤ L * Real.sqrt (2 * m)

def retained (p m L : ℝ) (z : ℕ) : ℝ :=
  ∑ x ∈ window p m L z, mass p z x

/-- Chebyshev's bound for a central fibre, with a general variance bound. -/
theorem retained_lower {p m L : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 0 < m) (hL : 0 < L) {z : ℕ}
    (hv : ∑ x ∈ range (z + 1), ((x : ℝ) - z * p) ^ 2 * mass p z x ≤ 2 * m) :
    1 - 1 / L ^ 2 ≤ retained p m L z := by
  let R := L * Real.sqrt (2 * m)
  have hR : 0 ≤ R := by unfold R; positivity
  have hR2 : R ^ 2 = L ^ 2 * (2 * m) := by
    unfold R
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  let D := (range (z + 1)) \ window p m L z
  have hsum : (∑ x ∈ D, mass p z x) + retained p m L z = 1 := by
    unfold D retained window
    rw [sum_sdiff (filter_subset _ _), sum_mass]
  have hbad : R ^ 2 * (∑ x ∈ D, mass p z x) ≤ 2 * m := by
    rw [mul_sum]
    refine le_trans (b := ∑ x ∈ D, ((x : ℝ) - z * p) ^ 2 * mass p z x) ?_ ?_
    · apply sum_le_sum
      intro x hx
      have ho := mem_sdiff.mp hx
      have ht : R < |(x : ℝ) - z * p| :=
        lt_of_not_ge fun h => ho.2 (mem_filter.mpr ⟨ho.1, h⟩)
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg hp hp' z x)
      exact (pow_le_pow_left₀ hR ht.le 2).trans_eq (sq_abs _)
    · refine le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_) hv
      intro x _ _
      exact mul_nonneg (sq_nonneg _) (mass_nonneg hp hp' z x)
  have hprob : (∑ x ∈ D, mass p z x) ≤ 1 / L ^ 2 := by
    rw [hR2] at hbad
    apply (le_div_iff₀ (by positivity : 0 < L ^ 2)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * m)
    simpa only [mul_assoc, mul_comm, mul_left_comm, one_mul] using hbad
  linarith

theorem central_retained {a b L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 16 ≤ a + b) (hL : 0 < L) {z : ℕ}
    (hz : |(z : ℝ) - (a + b)| ≤ 4 * Real.sqrt (a + b)) :
    1 - 1 / L ^ 2 ≤ retained (a / (a + b)) (min a b) L z :=
  retained_lower (by positivity) ((div_le_one (add_pos ha hb)).mpr (by linarith))
    (lt_min ha hb) hL (central_variance ha hb hab hz)

/-- The atom after first fixing the sum and then retaining the window. -/
def truncated (p m L : ℝ) (z x : ℕ) : ℝ :=
  if x ∈ window p m L z then mass p z x / retained p m L z else 0

private theorem sqrt_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a + b) * Real.sqrt (min a b) ≤ 2 * Real.sqrt a * Real.sqrt b := by
  have hm : 0 < min a b := lt_min ha hb
  have hmul : (a + b) * min a b ≤ 2 * (a * b) := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right a b) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left a b) hb.le
    nlinarith
  rw [← Real.sqrt_mul (add_pos ha hb).le, mul_assoc, ← Real.sqrt_mul ha.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_pos ha hb]

/-- A lower bound for the mass of the central total controls all atoms
of its fibre. -/
theorem mass_le {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 0 < c) {z : ℕ}
    (hz : c / Real.sqrt (a + b) ≤ poissonWeight (a + b) z)
    {x : ℕ} (hx : x ≤ z) :
    mass (a / (a + b)) z x ≤ 2 / (c * Real.sqrt (min a b)) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hs := add_pos ha₀ hb₀
  have hm : 0 < min a b := lt_min ha₀ hb₀
  have hp : a / (a + b) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hu := LambertDigits.Digits.Foundation.Resonant.poissonWeight_le_inv_sqrt ha x
  have hv := LambertDigits.Digits.Foundation.Resonant.poissonWeight_le_inv_sqrt hb (z - x)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c / Real.sqrt (a + b))
  calc
    _ ≤ poissonWeight (a + b) z * mass (a / (a + b)) z x :=
      mul_le_mul_of_nonneg_right hz (mass_nonneg (by positivity) hp z x)
    _ = poissonWeight a x * poissonWeight b (z - x) := (joint_eq hs hx).symm
    _ ≤ 1 / Real.sqrt a * (1 / Real.sqrt b) :=
      mul_le_mul hu hv (poissonWeight_pos hb₀ _).le (by positivity)
    _ ≤ _ := by
      have hsa := Real.sqrt_pos.mpr ha₀
      have hsb := Real.sqrt_pos.mpr hb₀
      have hsm := Real.sqrt_pos.mpr hm
      have hsu := Real.sqrt_pos.mpr hs
      field_simp
      nlinarith [sqrt_product ha₀ hb₀]

/-- Joint central-total and window conditioning with the constant 13. -/
theorem truncated_le {a b L c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 16 ≤ a + b)
    (hL : 2 ≤ L) (hc : 0 < c) {z : ℕ}
    (hz : |(z : ℝ) - (a + b)| ≤ 4 * Real.sqrt (a + b))
    (hlower : c / Real.sqrt (a + b) ≤ poissonWeight (a + b) z) (x : ℕ) :
    truncated (a / (a + b)) (min a b) L z x ≤ 13 / (c * Real.sqrt (min a b)) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hm : 0 < min a b := lt_min ha₀ hb₀
  have hL₀ : 0 < L := by linarith
  have hL' : 1 / L ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hret := central_retained ha₀ hb₀ hab hL₀ hz
  have hgood : 3 / 4 ≤ retained (a / (a + b)) (min a b) L z := by linarith
  unfold truncated
  split
  · next hx =>
      have hx' : x ≤ z := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
      apply (div_le_iff₀ (by linarith : 0 < retained (a / (a + b)) (min a b) L z)).mpr
      calc
        _ ≤ 2 / (c * Real.sqrt (min a b)) := mass_le ha hb hc hlower hx'
        _ ≤ 13 / (c * Real.sqrt (min a b)) * (3 / 4) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hgood (by positivity)
  · positivity

end LambertDigits.Resonance.Lattice.SplitPoisson

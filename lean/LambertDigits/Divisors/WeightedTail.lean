import LambertDigits.Divisors.ExponentBounds
import LambertDigits.Divisors.PowerTail
import LambertDigits.Thin.Weights

/-! # The uniform weighted coefficient tail

This gives `eq:pisot-unit-tail` uniformly over all finite unit restrictions.
The exact coefficient exponent is retained throughout.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- A fixed constant absorbing the logarithmic unit weight. -/
def unitWeightPowerConstant : ℝ :=
  (4 : ℝ) ^ ((3 : ℝ) / 20) / (((3 : ℝ) / 20) * Real.log 2)

theorem unitWeightPowerConstant_pos : 0 < unitWeightPowerConstant := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold unitWeightPowerConstant
  positivity

/-- `eq:pisot-unit-tail`: the elementary logarithmic unit weight is
bounded by a fixed small positive power, uniformly in the prime cutoff. -/
theorem smallPrimeWeight_le_power {a z : ℕ} (ha : 1 ≤ a) :
    LambertDigits.Thin.smallPrimeWeight z a ≤
      unitWeightPowerConstant * (a : ℝ) ^ ((3 : ℝ) / 20) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    LambertDigits.Thin.smallPrimeWeight z a ≤ Real.logb 2 (4 * (a : ℝ)) :=
      LambertDigits.Thin.smallPrimeWeight_le_log ha
    _ = Real.log (4 * (a : ℝ)) / Real.log 2 := rfl
    _ ≤ ((4 * (a : ℝ)) ^ ((3 : ℝ) / 20) / ((3 : ℝ) / 20)) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_rpow_div (by positivity) (by norm_num)) hlog.le
    _ = unitWeightPowerConstant * (a : ℝ) ^ ((3 : ℝ) / 20) := by
      rw [Real.mul_rpow (by norm_num) ha0]
      dsimp [unitWeightPowerConstant]
      ring

/-- The coefficient quarter moment and the unit weight together have
summand exponent minus three fifths. -/
theorem weighted_coefficient_pointwise {c : ℕ → ℤ} {α C : ℝ}
    (hC : 0 ≤ C)
    (hco : ∀ a : ℕ, 0 < a → |(c a : ℝ)| ^ (α / 4) ≤ C * (a : ℝ) ^ (1 / 4 : ℝ))
    {a z : ℕ} (ha : 0 < a) :
    |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight z a / (a : ℝ) ≤
      (C * unitWeightPowerConstant) * (a : ℝ) ^ (-(3 : ℝ) / 5) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hw : 0 ≤ LambertDigits.Thin.smallPrimeWeight z a :=
    zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight z a)
  have he : (1 / 4 : ℝ) + 3 / 20 - 1 = -(3 : ℝ) / 5 := by norm_num
  calc
    _ ≤ (C * (a : ℝ) ^ (1 / 4 : ℝ)) *
        (unitWeightPowerConstant * (a : ℝ) ^ ((3 : ℝ) / 20)) / (a : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (hco a ha) (smallPrimeWeight_le_power ha) hw (by positivity)) haR.le
    _ = (C * unitWeightPowerConstant) *
        ((a : ℝ) ^ (1 / 4 : ℝ) * (a : ℝ) ^ ((3 : ℝ) / 20) / (a : ℝ)) := by ring
    _ = (C * unitWeightPowerConstant) * (a : ℝ) ^ (-(3 : ℝ) / 5) := by
      rw [← Real.rpow_add haR]
      have hdiv : (a : ℝ) ^ ((1 / 4 : ℝ) + 3 / 20) / (a : ℝ) =
          (a : ℝ) ^ (-(3 : ℝ) / 5) := by
        simpa only [Real.rpow_one, he] using
          (Real.rpow_sub haR ((1 / 4 : ℝ) + 3 / 20) 1).symm
      rw [hdiv]

/-- `eq:pisot-unit-tail`: finite weighted tails have a common one-half
power bound for every finite unit restriction. -/
theorem weighted_coefficient_finite_tail {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℕ) (y : ℝ), 1 ≤ y →
      ∀ A : Finset ℕ, (∀ a ∈ A, c a ≠ 0 ∧ y ≤ (a : ℝ)) →
      (∑ a ∈ A, |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight z a / (a : ℝ)) ≤
        C * y ^ (-(1 : ℝ) / 2) := by
  obtain ⟨K, hK, hco⟩ := coefficient_quarter_moment_bound hα hc
  obtain ⟨C_S, hC_S, hcount⟩ := hS
  refine ⟨(K * unitWeightPowerConstant) * powerTailConstant * C_S, by
    exact mul_pos (mul_pos (mul_pos hK unitWeightPowerConstant_pos)
      powerTailConstant_pos) hC_S, ?_⟩
  intro z y hy A hA
  have hp := sparse_power_finite_tail (Function.support c) C_S hC_S.le hcount hy A hA
  calc
    _ ≤ ∑ a ∈ A, (K * unitWeightPowerConstant) * (a : ℝ) ^ (-(3 : ℝ) / 5) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha1 : (1 : ℝ) ≤ a := hy.trans (hA a ha).2
      have ha0 : 0 < a := by exact_mod_cast (zero_lt_one.trans_le ha1)
      exact weighted_coefficient_pointwise hK.le hco ha0
    _ = (K * unitWeightPowerConstant) * ∑ a ∈ A, (a : ℝ) ^ (-(3 : ℝ) / 5) := by
      rw [Finset.mul_sum]
    _ ≤ (K * unitWeightPowerConstant) *
        (powerTailConstant * C_S * y ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hp (mul_pos hK unitWeightPowerConstant_pos).le
    _ = _ := by ring

/-- `eq:pisot-unit-tail`: the infinite weighted tail is summable and
has the printed one-half decay, uniformly in the finite set of unit primes. -/
theorem weighted_coefficient_tail {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℕ) (y : ℝ), 1 ≤ y →
      Summable (fun a : ℕ => if c a ≠ 0 ∧ y ≤ (a : ℝ) then
        |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight z a / (a : ℝ) else 0) ∧
      (∑' a : ℕ, if c a ≠ 0 ∧ y ≤ (a : ℝ) then
        |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight z a / (a : ℝ) else 0) ≤
        C * y ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := weighted_coefficient_finite_tail hα hc hS
  refine ⟨C, hC, ?_⟩
  intro z y hy
  let f : ℕ → ℝ := fun a => if c a ≠ 0 ∧ y ≤ (a : ℝ) then
    |(c a : ℝ)| ^ (α / 4) * LambertDigits.Thin.smallPrimeWeight z a / (a : ℝ) else 0
  have hf : 0 ≤ f := by
    intro a
    dsimp [f]
    split_ifs
    · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight z a))) (Nat.cast_nonneg a)
    · exact le_rfl
  have hfinite (A : Finset ℕ) : (∑ a ∈ A, f a) ≤ C * y ^ (-(1 : ℝ) / 2) := by
    have hh := hbound z y hy (A.filter (fun a => c a ≠ 0 ∧ y ≤ (a : ℝ)))
      (fun a ha => (Finset.mem_filter.mp ha).2)
    simpa only [Finset.sum_filter, f] using hh
  exact ⟨summable_of_sum_le hf hfinite, Real.tsum_le_of_sum_le hf hfinite⟩

#print axioms smallPrimeWeight_le_power
#print axioms weighted_coefficient_pointwise
#print axioms weighted_coefficient_finite_tail
#print axioms weighted_coefficient_tail

end LambertDigits.Divisors

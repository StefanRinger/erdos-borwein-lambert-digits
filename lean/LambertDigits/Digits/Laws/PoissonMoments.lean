import Mathlib.Probability.Distributions.Poisson.Basic
import LambertDigits.Digits.Laws.Phases

/-! # The unit Poisson law has an integrable identity and mean one. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology NNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The actual unit-rate Poisson column law. -/
def poissonOne : Measure ℕ := poissonMeasure 1

instance : IsProbabilityMeasure poissonOne := by
  unfold poissonOne
  infer_instance

theorem hasSum_poissonOne_firstMoment :
    HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ) * (n : ℝ)) 1 := by
  have hbase : HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ)) 1 := by
    simpa using hasSum_one_poissonMeasure (1 : ℝ≥0)
  have hsucc : HasSum
      (fun n : ℕ => Real.exp (-1) / ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)) 1 := by
    apply hbase.congr_fun
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have h := (hasSum_nat_add_iff
    (f := fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ) * (n : ℝ)) 1).mp hsucc
  simpa using h

theorem integrable_poissonOne_natCast : Integrable (fun n : ℕ => (n : ℝ)) poissonOne := by
  rw [poissonOne, integrable_poissonMeasure_iff]
  simpa using hasSum_poissonOne_firstMoment.summable

theorem integral_poissonOne_natCast : (∫ n : ℕ, (n : ℝ) ∂poissonOne) = 1 := by
  rw [poissonOne, integral_poissonMeasure]
  simpa only [NNReal.coe_one, neg_mul, mul_one, one_pow, mul_one, smul_eq_mul] using
    hasSum_poissonOne_firstMoment.tsum_eq

theorem integrable_poissonOne_paritySign :
    Integrable (fun n : ℕ => (-1 : ℝ) ^ n) poissonOne := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall (fun n => by simp)

theorem integral_poissonOne_paritySign :
    (∫ n : ℕ, (-1 : ℝ) ^ n ∂poissonOne) = Real.exp (-2) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).mul_left (Real.exp (-1))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  norm_num at h
  have hw : HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ) * (-1 : ℝ) ^ n)
      (Real.exp (-2)) := by
    apply h.congr_fun
    intro n
    ring
  rw [poissonOne, integral_poissonMeasure]
  simpa only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul] using hw.tsum_eq

theorem integral_poissonOne_even :
    (∫ n : ℕ, (if n % 2 = 0 then 1 else 0 : ℝ) ∂poissonOne) =
      (1 + Real.exp (-2)) / 2 := by
  have hp (n : ℕ) : (if n % 2 = 0 then 1 else 0 : ℝ) = (1 + (-1 : ℝ) ^ n) / 2 := by
    rw [neg_one_pow_eq_pow_mod_two]
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;> norm_num [hn]
  simp_rw [hp]
  rw [integral_div, integral_add (integrable_const 1) integrable_poissonOne_paritySign,
    integral_poissonOne_paritySign]
  simp

theorem integral_poissonOne_odd :
    (∫ n : ℕ, (if n % 2 = 1 then 1 else 0 : ℝ) ∂poissonOne) =
      (1 - Real.exp (-2)) / 2 := by
  have hp (n : ℕ) : (if n % 2 = 1 then 1 else 0 : ℝ) = (1 - (-1 : ℝ) ^ n) / 2 := by
    rw [neg_one_pow_eq_pow_mod_two]
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;> norm_num [hn]
  simp_rw [hp]
  rw [integral_div, integral_sub (integrable_const 1) integrable_poissonOne_paritySign,
    integral_poissonOne_paritySign]
  simp

/-- Exact probability of the next parity bit, for every carry a and binary digit b. -/
theorem integral_poissonOne_parity (a b : ℕ) (hb : b < 2) :
    (∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂poissonOne) =
      if a % 2 = b then (1 + Real.exp (-2)) / 2 else (1 - Real.exp (-2)) / 2 := by
  by_cases hab : a % 2 = b
  · rw [if_pos hab]
    have heq : (fun n : ℕ => (if (n + a) % 2 = b then 1 else 0 : ℝ)) =
        fun n : ℕ => (if n % 2 = 0 then 1 else 0 : ℝ) := by
      funext n
      have hp : (n + a) % 2 = b ↔ n % 2 = 0 := by omega
      simp only [hp]
    rw [heq, integral_poissonOne_even]
  · rw [if_neg hab]
    have heq : (fun n : ℕ => (if (n + a) % 2 = b then 1 else 0 : ℝ)) =
        fun n : ℕ => (if n % 2 = 1 then 1 else 0 : ℝ) := by
      funext n
      have hp : (n + a) % 2 = b ↔ n % 2 = 1 := by omega
      simp only [hp]
    rw [heq, integral_poissonOne_odd]

theorem integral_poissonOne_parity_bounds (a b : ℕ) (hb : b < 2) :
    (1 - Real.exp (-2)) / 2 ≤
        (∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂poissonOne) ∧
      (∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂poissonOne) ≤
        (1 + Real.exp (-2)) / 2 := by
  rw [integral_poissonOne_parity a b hb]
  split_ifs <;> constructor <;> linarith [Real.exp_pos (-2)]

end
end LambertDigits.Digits.Laws

import LambertDigits.Divisors.TraceDecay
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponential bounds for the exact bilateral Pisot kernel

The bounds apply to every integer shift and every fixed polynomial weight,
as required in the two comparisons of  `thm:pisot-large-divisors`.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace LambertDigits.Divisors

/-- The two halves of the genuine trace kernel have one common geometric bound. -/
theorem traceKernel_geometric_bound {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ i : ℤ, |traceKernel hβ i| ≤ C * ρ ^ i.natAbs := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := traceKernel_backward_decay hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ.1
  let C' := max C 1
  let ρ' := max β⁻¹ ρ
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le hρ0 (le_max_right _ _)
  have hρ'1 : ρ' < 1 := max_lt (inv_lt_one_of_one_lt₀ hβ.1) hρ1
  refine ⟨C', hC', ρ', hρ'0, hρ'1, ?_⟩
  have hback (n : ℕ) : |traceKernel hβ (-(n : ℤ))| ≤ C' * ρ' ^ n :=
    (hb n).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hρ0.le (le_max_right _ _) n)
      (pow_nonneg hρ0.le n) hC'.le)
  intro i
  rcases le_or_gt i 0 with hi | hi
  · have he : i = -((i.natAbs : ℕ) : ℤ) := Int.eq_neg_natAbs_of_nonpos hi
    calc
      |traceKernel hβ i| = |traceKernel hβ (-(i.natAbs : ℤ))| := by rw [← he]
      _ ≤ C' * ρ' ^ i.natAbs := hback _
  · have he : i = (i.natAbs : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hi]
    have hn : 0 < i.natAbs := Int.natAbs_pos.mpr hi.ne'
    calc
      |traceKernel hβ i| = |traceKernel hβ (i.natAbs : ℤ)| :=
        congrArg (fun z : ℤ => |traceKernel hβ z|) he
      _ = (β⁻¹) ^ i.natAbs := by
        rw [traceKernel_pos hβ hn, abs_of_pos (by positivity), inv_pow]
      _ ≤ ρ' ^ i.natAbs := pow_le_pow_left₀ (inv_nonneg.mpr hβ0.le) (le_max_left _ _) _
      _ ≤ C' * ρ' ^ i.natAbs := le_mul_of_one_le_left (by positivity) (le_max_right _ _)

/-- A natural power is the exponential of its logarithm times the exponent. -/
theorem pow_eq_exp_log_mul {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ρ ^ n = Real.exp (Real.log ρ * n) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hρ]

/-- The genuine bilateral kernel decays exponentially in the absolute index. -/
theorem traceKernel_exponential_bound {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ i : ℤ, |traceKernel hβ i| ≤ C * Real.exp (-c * (i.natAbs : ℝ)) := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := traceKernel_geometric_bound hβ
  refine ⟨C, hC, -Real.log ρ, neg_pos.mpr (Real.log_neg hρ0 hρ1), ?_⟩
  intro i
  simpa only [neg_neg, ← pow_eq_exp_log_mul hρ0] using hb i

/-- Every polynomially weighted exponential is summable on the natural numbers. -/
theorem summable_nat_polynomial_exp {c : ℝ} (hc : 0 < c) (e : ℕ) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ e * Real.exp (-c * (n : ℝ))) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hs := shifted_polynomial_geometric_summable (Real.exp_pos (-c)) hr e 1
  convert hs using 1
  funext n
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1 <;> ring

/-- Every polynomially weighted exponential is summable on the full integer line. -/
theorem summable_int_polynomial_exp {c : ℝ} (hc : 0 < c) (e : ℕ) :
    Summable (fun h : ℤ => (1 + (h.natAbs : ℝ)) ^ e *
      Real.exp (-c * (h.natAbs : ℝ))) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.natAbs_natCast] using summable_nat_polynomial_exp hc e
  · convert (summable_nat_add_iff 1).mpr (summable_nat_polynomial_exp hc e) using 1
    funext n
    change (1 + ((-((n+1 : ℕ) : ℤ)).natAbs : ℝ)) ^ e *
      Real.exp (-c * ((-((n+1 : ℕ) : ℤ)).natAbs : ℝ)) = _
    rw [Int.natAbs_neg, Int.natAbs_natCast]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.traceKernel_geometric_bound
#print axioms LambertDigits.Divisors.pow_eq_exp_log_mul
#print axioms LambertDigits.Divisors.traceKernel_exponential_bound
#print axioms LambertDigits.Divisors.summable_nat_polynomial_exp
#print axioms LambertDigits.Divisors.summable_int_polynomial_exp

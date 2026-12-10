import LambertDigits.Foundations.Analytic.OriginalSeriesNormalForm
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceExteriorSources
import LambertDigits.NumberFields.Galois.UnitSums

/-! Original source geometry and its full signed-weight prefix mass. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-weighted-tail (Equation 3.13), every original source
lies below twice its actual integer height plus one fixed constant. -/
theorem originalSourceHeightBound (r : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (n : ℤ) ≤ 2 * d.height r n + C := by
  obtain ⟨N, hN⟩ := d.eventually_twice_exponent_le ⌈d.C⌉₊ (Nat.le_ceil _)
  let C := 2 * ∑ n ∈ range N, d.exponent n
  refine ⟨C, ?_⟩
  intro n
  have hdiv := Nat.div_le_self (d.exponent n) r
  have hE : 2 * d.exponent n ≤ n + C := by
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (Nat.le_add_right _ _)
    · have hsmall : d.exponent n ≤ ∑ j ∈ range N, d.exponent j :=
        single_le_sum (fun j hj => Nat.zero_le _) (mem_range.mpr (by omega))
      dsimp only [C]
      omega
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.height
  omega

/-- Paper: eq:res-weighted-tail (Equation 3.13), original source
weights retain the proved linear prefix bound despite signs and zeros. -/
theorem originalWeightPrefixBound {r : ℕ} (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      (∑ n ∈ Ioc 0 N, |originalSourceWeight d r n|) ≤ K * N := by
  obtain ⟨A,hA,hpref⟩ := d.exists_unitMark_linear_prefix
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (d.two_le_c.trans' (by norm_num : 1 ≤ 2))
  refine ⟨(c : ℝ)^r*A, mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hc) _) hA, ?_⟩
  intro N
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (c : ℝ)^r * |(d.unitMark n : ℝ)| := by
      apply sum_le_sum
      intro n hn
      have hsub : d.subcell r n ≤ r :=
        (Nat.mod_lt (d.exponent n) (by omega : 0 < r)).le
      rw [originalSourceWeight, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hc) _)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc hsub) (abs_nonneg (d.unitMark n : ℝ))
    _ = (c : ℝ)^r * ∑ n ∈ Ioc 0 N, |(d.unitMark n : ℝ)| := (mul_sum _ _ _).symm
    _ ≤ (c : ℝ)^r * (A * N) :=
      mul_le_mul_of_nonneg_left (hpref N) (pow_nonneg (zero_le_one.trans hc) _)
    _ = _ := by ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalSourceHeightBound
#print axioms LambertDigits.Foundations.Analytic.originalWeightPrefixBound

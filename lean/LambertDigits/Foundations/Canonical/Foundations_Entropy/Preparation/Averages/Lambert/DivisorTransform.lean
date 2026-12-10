import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Orbit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Approx
import Mathlib.NumberTheory.Divisors

/-! # The Lambert transform of a divisor sum

The exchange of the geometric sum over multiples with the divisor sum gives the
faithful arithmetic-series interpretation needed in Theorem and Proposition.
All exchanges are justified by absolute summability.
-/

open Finset

namespace LambertDigits.Averages

/-- Index of the `(j+1)`-st positive multiple in a series indexed from one. -/
def multipleIndex (q j : ℕ) : ℕ := q * (j + 1) - 1

/-- Adding back the positive-series offset recovers the positive multiple. -/
theorem multipleIndex_add_one {q : ℕ} (hq : 0 < q) (j : ℕ) :
    multipleIndex q j + 1 = q * (j + 1) := by
  exact Nat.sub_add_cancel (by nlinarith)

/-- Positive multiples have distinct series indices. -/
theorem multipleIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (multipleIndex q) := by
  intro a b hab
  have h := congrArg (fun n : ℕ => n + 1) hab
  rw [multipleIndex_add_one hq, multipleIndex_add_one hq] at h
  exact Nat.add_right_cancel (mul_left_cancel₀ hq.ne' h)

/-- Divisibility is exactly membership in the range of the positive-multiple index. -/
theorem mem_range_multipleIndex {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n ∈ Set.range (multipleIndex q) ↔ q ∣ n + 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [multipleIndex_add_one hq]
    exact dvd_mul_right q (j + 1)
  · rintro ⟨j, hj⟩
    have hj0 : 0 < j := by nlinarith
    refine ⟨j - 1, ?_⟩
    simp only [multipleIndex, Nat.sub_add_cancel hj0]
    omega

/-- The geometric sum on the positive multiples of `q` is the Lambert denominator. -/
theorem hasSum_positive_multiples {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q) :
    HasSum (fun n : ℕ => if q ∣ n + 1 then 1 / (B : ℝ) ^ (n + 1) else 0)
      (1 / ((B : ℝ) ^ q - 1)) := by
  have hBq : 2 ≤ B ^ q := hB.trans (le_self_pow (by omega : 1 ≤ B) hq.ne')
  have hs := (summable_one_div_base_pow hBq).hasSum
  rw [tsum_one_div_base_pow hBq, Nat.cast_pow] at hs
  apply (multipleIndex_injective hq).hasSum_iff (fun n hn => ?_) |>.mp
  · apply hs.congr_fun
    intro j
    simp only [Function.comp_apply, multipleIndex_add_one hq, dvd_mul_right, if_true,
      pow_mul]
  · have hnd : ¬ q ∣ n + 1 := by rwa [← mem_range_multipleIndex hq]
    simp [hnd]

/-- The divisor-transform summand, with the paper's lower Lambert cutoff `q≥2`. -/
noncomputable def lambertDivisorTerm (B : ℕ) (c : ℕ → ℤ) (q n : ℕ) : ℝ :=
  if 2 ≤ q ∧ q ∣ n + 1 then (c q : ℝ) / (B : ℝ) ^ (n + 1) else 0

/-- Summing a single divisor row gives exactly its Lambert term. -/
theorem hasSum_lambertDivisorTerm {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (q : ℕ) :
    HasSum (lambertDivisorTerm B c q) (lambertTerm B c q) := by
  change HasSum (fun n => if 2 ≤ q ∧ q ∣ n + 1 then
    (c q : ℝ) / (B : ℝ) ^ (n + 1) else 0)
    (if 2 ≤ q then (c q : ℝ) / ((B : ℝ) ^ q - 1) else 0)
  by_cases hq : 2 ≤ q
  · simp only [hq, true_and, if_true]
    have hs : HasSum (fun n : ℕ => (c q : ℝ) *
        (if q ∣ n + 1 then 1 / (B : ℝ) ^ (n + 1) else 0))
        ((c q : ℝ) * (1 / ((B : ℝ) ^ q - 1))) :=
      (hasSum_positive_multiples hB (by omega : 0 < q)).mul_left (c q : ℝ)
    simpa only [mul_ite, mul_one_div, mul_zero] using hs
  · simpa only [hq, false_and, if_false] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)

/-- Absolute values of divisor summands are obtained by taking absolute coefficients. -/
theorem norm_lambertDivisorTerm (B : ℕ) (c : ℕ → ℤ) (q n : ℕ) :
    ‖lambertDivisorTerm B c q n‖ = lambertDivisorTerm B (fun q => |c q|) q n := by
  by_cases h : 2 ≤ q ∧ q ∣ n + 1
  · have hb : 0 ≤ (B : ℝ) ^ (n + 1) := by positivity
    simp only [lambertDivisorTerm, if_pos h, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hb, Int.cast_abs]
  · simp [lambertDivisorTerm, h]

/-- Absolute Lambert terms are precisely the terms with absolute coefficients. -/
theorem norm_lambertTerm_eq {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ) (q : ℕ) :
    ‖lambertTerm B c q‖ = lambertTerm B (fun q => |c q|) q := by
  by_cases hq : 2 ≤ q
  · simp only [lambertTerm, hq, if_true, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_sub_one_pos hB (by omega : 1 ≤ q)), Int.cast_abs]
  · simp [lambertTerm, hq]

/-- Absolute convergence of all rows justifies the two-variable Lambert exchange. -/
theorem summable_lambertDivisorTerm {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : Summable (fun q : ℕ => ‖lambertTerm B c q‖)) :
    Summable (fun p : ℕ × ℕ => lambertDivisorTerm B c p.1 p.2) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun p => norm_nonneg _)).mpr
  have hs (q : ℕ) : HasSum (fun n : ℕ => ‖lambertDivisorTerm B c q n‖)
      ‖lambertTerm B c q‖ := by
    rw [norm_lambertTerm_eq hB]
    exact (hasSum_lambertDivisorTerm hB (fun q => |c q|) q).congr_fun
      (norm_lambertDivisorTerm B c q)
  exact ⟨fun q => (hs q).summable, hc.congr (fun q => (hs q).tsum_eq.symm)⟩

/-- The integer divisor-sum coefficients associated to a weighted Lambert series. -/
noncomputable def lambertDivisorSum (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ q ∈ n.divisors, if 2 ≤ q then c q else 0

/-- Each column is finite and equals the faithful divisor-sum series coefficient. -/
theorem tsum_lambertDivisorTerm_column (B : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    (∑' q : ℕ, lambertDivisorTerm B c q n) =
      (lambertDivisorSum c (n + 1) : ℝ) / (B : ℝ) ^ (n + 1) := by
  rw [tsum_eq_sum (s := (n + 1).divisors)]
  · simp only [lambertDivisorSum, Int.cast_sum, sum_div]
    apply sum_congr rfl
    intro q hq
    have hqd := (Nat.mem_divisors.mp hq).1
    by_cases hq2 : 2 ≤ q <;> simp [lambertDivisorTerm, hq2, hqd]
  · intro q hq
    have hqd : ¬ q ∣ n + 1 := fun hd => hq (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
    simp [lambertDivisorTerm, hqd]

/-- The weighted Lambert series is exactly the arithmetic series of its divisor sum.
This is the justified series exchange used in Theorem and Proposition.
-/
theorem lambert_eq_additiveSeries_divisorSum {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : Summable (fun q : ℕ => ‖lambertTerm B c q‖)) :
    lambert B c = additiveSeries B (lambertDivisorSum c) := by
  calc lambert B c = ∑' q : ℕ, ∑' n : ℕ, lambertDivisorTerm B c q n := by
        exact tsum_congr fun q => (hasSum_lambertDivisorTerm hB c q).tsum_eq.symm
    _ = ∑' n : ℕ, ∑' q : ℕ, lambertDivisorTerm B c q n := by
        have hh : Summable (Function.uncurry (lambertDivisorTerm B c)) :=
          summable_lambertDivisorTerm hB hc
        exact hh.tsum_comm.symm
    _ = additiveSeries B (lambertDivisorSum c) :=
        tsum_congr (tsum_lambertDivisorTerm_column B c)

end LambertDigits.Averages

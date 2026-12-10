import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Primes.Shifted.DilatedMoments
import LambertDigits.Divisors.PolynomialLambert
import LambertDigits.Applications.Extensions.ThinQuadraticKernels
import LambertDigits.Pisot.Twist.FibonacciSequences
import LambertDigits.Pisot.Transfer.GoldenPisot

/-! # Exact Fibonacci identities on each parity class

The existing bounded two-weight Lambert identity and Binet formula are
used at arbitrary positive indices. No primality assumption is introduced
into these analytic identities.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Applications.Extensions LambertDigits.Divisors
open scoped Classical BigOperators goldenRatio

namespace LambertDigits.Primes.Shifted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The actual Fibonacci subsum over an arbitrary set of positive indices. -/
abbrev fibonacciValue (A : Set ℕ) : ℝ := fibonacciPrimeSeries A

/-- The ordinary indicator has the boundedness required by the existing kernels. -/
theorem indicatorCoefficients_abs_le_one (A : Set ℕ) (n : ℕ) :
    |(indicatorCoefficients A n : ℝ)| ≤ 1 := by
  by_cases hn : n ∈ A <;> simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, hn]

/-- Fixed dilation preserves a uniform coefficient bound. -/
theorem dilateCoefficient_abs_le_one {c : ℕ → ℤ}
    (hc : ∀ n : ℕ, |(c n : ℝ)| ≤ 1) (k n : ℕ) :
    |(dilateCoefficient k c n : ℝ)| ≤ 1 := by
  by_cases hk : k ∣ n <;> simp [dilateCoefficient, hk, hc]

/-- `cor:pisot-prime-shifts`: zero-padding along a positive dilation
is the exact base-power reindexing of the actual Lambert value. -/
theorem lambertValue_dilate (β : ℝ) {k : ℕ} (hk : 0 < k) (c : ℕ → ℤ) :
    lambertValue β (dilateCoefficient k c) = lambertValue (β^k) c := by
  let d : ℕ+ → ℕ+ := fun n => ⟨k*(n : ℕ), Nat.mul_pos hk n.pos⟩
  let F : ℕ+ → ℝ := fun n => (dilateCoefficient k c (n : ℕ) : ℝ)/(β^(n : ℕ)-1)
  have hd : Function.Injective d := by
    intro a b hab
    apply Subtype.ext
    have he := congrArg (fun z : ℕ+ => (z : ℕ)) hab
    exact Nat.eq_of_mul_eq_mul_left hk he
  have hs : Function.support F ⊆ Set.range d := by
    intro n hn
    have hkn : k ∣ (n : ℕ) := by
      by_contra hnot
      exact hn (by simp [F, dilateCoefficient, hnot])
    have hp : 0 < (n : ℕ)/k := Nat.div_pos (Nat.le_of_dvd n.pos hkn) hk
    refine ⟨⟨(n : ℕ)/k, hp⟩, ?_⟩
    apply Subtype.ext
    exact Nat.mul_div_cancel' hkn
  have he (n : ℕ+) : F (d n) = (c (n : ℕ) : ℝ)/((β^k)^(n : ℕ)-1) := by
    dsimp [F, d, dilateCoefficient]
    rw [if_pos (dvd_mul_right k (n : ℕ)), Nat.mul_div_cancel_left _ hk, pow_mul]
  exact (hd.tsum_eq hs).symm.trans (tsum_congr he)

/-- Subtraction of bounded coefficient sequences is subtraction of the
actual absolutely convergent Lambert values. -/
theorem lambertValue_sub_bounded {β : ℝ} (hβ : 1 < β) (c d : ℕ → ℤ)
    (hc : ∀ n : ℕ, |(c n : ℝ)| ≤ 1) (hd : ∀ n : ℕ, |(d n : ℝ)| ≤ 1) :
    lambertValue β (fun a => c a-d a) = lambertValue β c-lambertValue β d := by
  have hsc := summable_lambertValue_terms (c := c) (C := 1) (e := 0) hβ
    (fun n hn => by simpa using hc n)
  have hsd := summable_lambertValue_terms (c := d) (C := 1) (e := 0) hβ
    (fun n hn => by simpa using hd n)
  unfold lambertValue
  simp_rw [Int.cast_sub, sub_div]
  exact hsc.tsum_sub hsd

/-- On odd indices the modulo-four character has square one. -/
theorem chiFour_sq_of_odd {a : ℕ} (ha : Odd a) : chiFour (a : ℤ)^2=1 := by
  rw [chiFour, ZMod.χ₄_int_eq_if_mod_four]
  have hmod : (a : ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp ha
  simp only [hmod, one_ne_zero, if_false]
  split_ifs <;> norm_num

/-- The quotient character is a product of the two integer characters
whenever the divisor index is odd. -/
theorem chiFour_div_of_odd_index {a n : ℕ} (ha : Odd a) (han : a ∣ n) :
    chiFour ((n/a : ℕ) : ℤ) = chiFour (n : ℤ)*chiFour (a : ℤ) := by
  have hm : chiFour (a : ℤ)*chiFour ((n/a : ℕ) : ℤ) = chiFour (n : ℤ) := by
    simp only [chiFour, Int.cast_natCast, ← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' han]
  calc
    _ = (chiFour (a : ℤ)^2)*chiFour ((n/a : ℕ) : ℤ) := by rw [chiFour_sq_of_odd ha, one_mul]
    _ = (chiFour (a : ℤ)*chiFour ((n/a : ℕ) : ℤ))*chiFour (a : ℤ) := by ring
    _ = _ := by rw [hm]

/-- The signed coefficient sequence for an odd Fibonacci index set. -/
def oddFibonacciCoefficients (A : Set ℕ) (a : ℕ) : ℤ :=
  chiFour (a : ℤ)*indicatorCoefficients A a

/-- The exact bounded divisor convolution on an arbitrary odd index set. -/
theorem lambertConvolution_odd_set (A : Set ℕ) (hA : ∀ a ∈ A, Odd a) (n : ℕ) :
    lambertConvolution (indicatorCoefficients A) (fun j => chiFour (j : ℤ)) n =
      chiFour (n : ℤ)*fullDivisorSum (oddFibonacciCoefficients A) n := by
  unfold lambertConvolution fullDivisorSum
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  by_cases haA : a ∈ A
  · simp only [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, haA, if_pos,
      one_mul, oddFibonacciCoefficients, mul_one]
    exact chiFour_div_of_odd_index (hA a haA) (Nat.dvd_of_mem_divisors ha)
  · simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, haA, oddFibonacciCoefficients]

/-- The even-index kernel is the exact difference of its two Lambert values. -/
theorem periodicKernelSeries_chiOdd_eq_difference {β : ℝ} (hβ : 1 < β)
    (c : ℕ → ℤ) (hc : ∀ n : ℕ, |(c n : ℝ)| ≤ 1) :
    periodicKernelSeries β c chiOdd =
      lambertValue β (fun a => c a-dilateCoefficient 2 c a) := by
  rw [lambertValue_sub_bounded hβ c (dilateCoefficient 2 c) hc
    (dilateCoefficient_abs_le_one hc 2), lambertValue_dilate β (by norm_num)]
  have hsc := summable_lambertValue_terms (c := c) (C := 1) (e := 0) hβ
    (fun n hn => by simpa using hc n)
  have hsd := summable_lambertValue_terms (c := c) (C := 1) (e := 0)
    (one_lt_pow₀ hβ (by norm_num : (2 : ℕ) ≠ 0))
    (fun n hn => by simpa using hc n)
  unfold periodicKernelSeries lambertValue
  rw [← hsc.tsum_sub hsd]
  apply tsum_congr
  intro a
  rw [chiOdd_lambert_row hβ a, reciprocal_quadratic_kernel (one_lt_pow₀ hβ a.pos.ne')]
  have he : (β^(a : ℕ))^2 = (β^2)^(a : ℕ) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he]
  ring

/-- `cor:pisot-prime-shifts`: the genuine Fibonacci subsum on odd
indices is the character-twisted divisor series in the golden base. -/
theorem fibonacciValue_odd (A : Set ℕ) (hA : ∀ a ∈ A, Odd a) :
    fibonacciValue A = Real.sqrt 5 *
      betaSeries φ (fun n => chiFour (n : ℤ)*fullDivisorSum (oddFibonacciCoefficients A) n) := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, by norm_num⟩
  have hβ : 1 < φ := goldenRatio_isPisot.1
  have he : fibonacciValue A = Real.sqrt 5 * periodicKernelSeries φ (indicatorCoefficients A) chiFour := by
    unfold fibonacciValue fibonacciPrimeSeries periodicKernelSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    by_cases ha : (a : ℕ) ∈ A
    · simp only [ha, if_pos, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, Int.cast_one, one_mul]
      rw [chiFour_lambert_row hβ a]
      simpa only [LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one, Int.cast_natCast,
        LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, quadraticDiscriminant,
        Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_pow, mul_neg, mul_one,
        sub_neg_eq_add, show (1+4 : ℝ)=5 by norm_num, if_pos rfl, ite_true] using
        quadraticU_odd_reciprocal hp (hA _ ha)
    · simp [ha, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients]
  rw [he, periodicKernelSeriesEqBeta hβ _ _ (indicatorCoefficients_abs_le_one A) chiFour_abs_le_one]
  congr 1
  apply congrArg (betaSeries φ)
  funext n
  exact lambertConvolution_odd_set A hA n

/-- `cor:pisot-prime-shifts`: the genuine Fibonacci subsum on even
indices is the golden Lambert value of its doubling difference. -/
theorem fibonacciValue_even (A : Set ℕ) (hA : ∀ a ∈ A, Even a) :
    fibonacciValue A = Real.sqrt 5 * lambertValue φ
      (fun a => indicatorCoefficients A a-dilateCoefficient 2 (indicatorCoefficients A) a) := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, by norm_num⟩
  have hβ : 1 < φ := goldenRatio_isPisot.1
  rw [← periodicKernelSeries_chiOdd_eq_difference hβ _ (indicatorCoefficients_abs_le_one A)]
  unfold fibonacciValue fibonacciPrimeSeries periodicKernelSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  by_cases ha : (a : ℕ) ∈ A
  · simp only [ha, if_pos, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, Int.cast_one, one_mul]
    rw [chiOdd_lambert_row hβ a]
    have he := quadraticUReciprocalByParity hp (a : ℕ)
    simpa [LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one, LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one,
      quadraticDiscriminant, negativeOddIndices, Nat.not_odd_iff_even.mpr (hA _ ha),
      show (1+4 : ℝ)=5 by norm_num] using he
  · simp [ha, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients]

#print axioms indicatorCoefficients_abs_le_one
#print axioms dilateCoefficient_abs_le_one
#print axioms lambertValue_dilate
#print axioms lambertValue_sub_bounded
#print axioms chiFour_sq_of_odd
#print axioms chiFour_div_of_odd_index
#print axioms lambertConvolution_odd_set
#print axioms periodicKernelSeries_chiOdd_eq_difference
#print axioms fibonacciValue_odd
#print axioms fibonacciValue_even

end LambertDigits.Primes.Shifted

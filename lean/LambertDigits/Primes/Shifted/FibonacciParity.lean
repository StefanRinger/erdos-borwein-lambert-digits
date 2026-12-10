import LambertDigits.Primes.Shifted.ShiftedPrimeArithmetic
import LambertDigits.Primes.Shifted.KernelMomentTransfer
import LambertDigits.Primes.Shifted.MixedComparisonSlices

/-! # The literal parity decomposition of a general Fibonacci subsum -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators Topology goldenRatio symmDiff
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The odd part of the original index set. -/
def fibonacciOddPart (A : Set ℕ) : Set ℕ := {a | a∈A ∧ Odd a}

/-- The even part of the original index set. -/
def fibonacciEvenPart (A : Set ℕ) : Set ℕ := {a | a∈A ∧ Even a}

/-- The exact signed doubling difference of the original index set. -/
def fibonacciDoublingDifference (A : Set ℕ) (a : ℕ) : ℤ :=
  indicatorCoefficients A a-dilateCoefficient 2 (indicatorCoefficients A) a

/-- The two original parity subsums add to the original Fibonacci value. -/
theorem fibonacciValue_parity (A : Set ℕ) :
    fibonacciValue A=fibonacciValue (fibonacciOddPart A)+fibonacciValue (fibonacciEvenPart A) := by
  unfold fibonacciValue fibonacciPrimeSeries
  rw [← (fibonacciValue_summable (fibonacciOddPart A)).tsum_add
    (fibonacciValue_summable (fibonacciEvenPart A))]
  apply tsum_congr
  intro a
  by_cases ha : (a : ℕ)∈A
  · rcases Nat.even_or_odd (a : ℕ) with he|ho
    · simp [fibonacciOddPart, fibonacciEvenPart, ha, he, (Nat.not_odd_iff_even.mpr he)]
    · simp [fibonacciOddPart, fibonacciEvenPart, ha, ho, (Nat.not_even_iff_odd.mpr ho)]
  · simp [fibonacciOddPart, fibonacciEvenPart, ha]

/-- Every finite original Fibonacci subsum is an actual rational number. -/
theorem fibonacciValue_finite_rational {A : Set ℕ} (hA : A.Finite) :
    ∃ r : ℚ, fibonacciValue A=(r : ℝ) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp [fibonacciValue, fibonacciPrimeSeries]⟩
  | @insert a A ha hfin ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r+(if 0<a then (1 : ℚ)/(Nat.fib a : ℚ) else 0), ?_⟩
    rw [fibonacciValue_erase (insert a A) a]
    have he : insert a A \ {a}=A := by
      ext n
      simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
      aesop
    rw [he, hr]
    by_cases h : 0<a <;> simp [h]

/-- The doubling difference of two indicator functions stays in {-1,0,1}. -/
theorem fibonacciDoublingDifference_bound (A : Set ℕ) (a : ℕ) :
    |(fibonacciDoublingDifference A a : ℝ)|≤1 := by
  unfold fibonacciDoublingDifference dilateCoefficient indicatorCoefficients LambertDigits.Applications.Classical.setCoefficients
  split_ifs <;> norm_num

/-- The odd-character coefficient is bounded by one. -/
theorem oddFibonacciCoefficients_bound (A : Set ℕ) (a : ℕ) :
    |(oddFibonacciCoefficients A a : ℝ)|≤1 := by
  rw [oddFibonacciCoefficients, Int.cast_mul, abs_mul]
  exact (mul_le_mul (chiFour_abs_le_one _) (indicatorCoefficients_abs_le_one A a)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- The doubling difference of an even index set vanishes at every odd index. -/
theorem fibonacciDoublingDifference_odd_zero (A : Set ℕ) (hA : ∀ a∈A, Even a)
    {a : ℕ} (ha : Odd a) : fibonacciDoublingDifference A a=0 := by
  have hn : a∉A := fun h=>(Nat.not_even_iff_odd.mpr ha) (hA a h)
  have hd : ¬2∣a := by simpa only [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr ha)
  simp [fibonacciDoublingDifference, dilateCoefficient, indicatorCoefficients,
    LambertDigits.Applications.Classical.setCoefficients, hn, hd]

/-- The doubling difference inherits the original whole-tail moment. -/
theorem HasLargeDivisorMoment.fibonacciDoublingDifference {A : Set ℕ} {α : ℝ}
    (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) (hα : 0≤α) (hα1 : α≤1) :
    HasLargeDivisorMoment (fibonacciDoublingDifference A) α :=
  HasLargeDivisorMoment.sub hc (HasLargeDivisorMoment.dilate hc hα (by norm_num)) hα hα1

/-- The literal dilation indicator agrees at every natural index. -/
theorem dilate_indicator_eq_image {k : ℕ} (hk : 0<k) (A : Set ℕ) :
    dilateCoefficient k (indicatorCoefficients A)=indicatorCoefficients ((fun a=>k*a) '' A) := by
  funext n
  have he : n∈((fun a=>k*a) '' A) ↔ k∣n ∧ n/k∈A := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨dvd_mul_right _ _, by simpa only [Nat.mul_div_cancel_left _ hk] using ha⟩
    · rintro ⟨hkn,hA⟩
      exact ⟨n/k,hA,Nat.mul_div_cancel' hkn⟩
  by_cases hkn : k∣n <;> by_cases hnA : n/k∈A <;>
    simp [dilateCoefficient, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, he, hkn, hnA]

/-- The finite-support condition is exactly finite symmetric difference
between the original even set and its twofold dilation. -/
theorem support_fibonacciDoublingDifference (A : Set ℕ) :
    Function.support (fibonacciDoublingDifference A)=A ∆ ((fun a=>2*a) '' A) := by
  change Function.support (fun a=>indicatorCoefficients A a-dilateCoefficient 2 (indicatorCoefficients A) a)=_
  rw [dilate_indicator_eq_image (by norm_num : 0<2)]
  ext a
  by_cases ha : a∈A <;> by_cases hb : a∈((fun a=>2*a) '' A) <;>
    simp only [Function.mem_support, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients,
      Set.mem_symmDiff, ha, hb, if_true, if_false] <;> norm_num

/-- The general Fibonacci value is a single two-kernel power series,
scaled by sqrt(5), without separate assumptions on either summand. -/
theorem fibonacciValue_mixed_series (A : Set ℕ) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    fibonacciValue A=Real.sqrt 5*betaSeries φ (fun n : ℕ=>
      chiFour (n : ℤ)*fullDivisorSum (oddFibonacciCoefficients (fibonacciOddPart A)) n+
        fullDivisorSum (fibonacciDoublingDifference (fibonacciEvenPart A)) n) := by
  have hO := indicator_moment_mono (show fibonacciOddPart A⊆A from fun a ha=>ha.1) hα.le hc
  have hE := indicator_moment_mono (show fibonacciEvenPart A⊆A from fun a ha=>ha.1) hα.le hc
  have hcO := HasLargeDivisorMoment.oddFibonacci hO hα.le
  have hcE := HasLargeDivisorMoment.fibonacciDoublingDifference hE hα.le hα1
  have hsO := (twisted_moment_hasSum goldenRatio_isPisot hα hcO chiFour chiFour_abs_le_one).summable
  have hsE := (twisted_moment_hasSum goldenRatio_isPisot hα hcE (fun _=>1)
    (by intro n; norm_num)).summable
  have hsE' : Summable (fun n : ℕ=>
      (fullDivisorSum (fibonacciDoublingDifference (fibonacciEvenPart A)) (n+1) : ℝ)/φ^(n+1)) := by
    simpa only [one_mul] using hsE
  rw [betaSeries_add (β := φ)
    (u := fun n : ℕ=>chiFour (n : ℤ)*fullDivisorSum (oddFibonacciCoefficients (fibonacciOddPart A)) n)
    (e := fullDivisorSum (fibonacciDoublingDifference (fibonacciEvenPart A))) hsO hsE', fibonacciValue_parity A,
    fibonacciValue_odd _ (fun a ha=>ha.2), fibonacciValue_even _ (fun a ha=>ha.2),
    betaSeries_fullDivisorSum_eq_lambertValue (C := 1) (e := 0) goldenRatio_isPisot.1
      (fun a ha=>by simpa using fibonacciDoublingDifference_bound (fibonacciEvenPart A) a)]
  change _+Real.sqrt 5*lambertValue φ (fibonacciDoublingDifference (fibonacciEvenPart A))=_
  ring

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_parity
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_finite_rational
#print axioms LambertDigits.Primes.Shifted.fibonacciDoublingDifference_bound
#print axioms LambertDigits.Primes.Shifted.oddFibonacciCoefficients_bound
#print axioms LambertDigits.Primes.Shifted.fibonacciDoublingDifference_odd_zero
#print axioms LambertDigits.Primes.Shifted.HasLargeDivisorMoment.fibonacciDoublingDifference
#print axioms LambertDigits.Primes.Shifted.dilate_indicator_eq_image
#print axioms LambertDigits.Primes.Shifted.support_fibonacciDoublingDifference
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_mixed_series

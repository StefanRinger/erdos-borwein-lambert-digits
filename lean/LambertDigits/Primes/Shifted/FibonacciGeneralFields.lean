import LambertDigits.Primes.Shifted.FibonacciParity

/-! # The general mixed Fibonacci field criterion -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators Topology goldenRatio symmDiff
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Fibonacci subsums: membership of the complete original value
in the golden field forces the original odd index set to be finite.
No field hypothesis is placed on either parity subsum.
-/
theorem fibonacciOddPart_finite_of_field (A : Set ℕ) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α)
    (hx : fibonacciValue A∈IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) :
    (fibonacciOddPart A).Finite := by
  have hO := indicator_moment_mono (show fibonacciOddPart A⊆A from fun a ha=>ha.1) hα.le hc
  have hE := indicator_moment_mono (show fibonacciEvenPart A⊆A from fun a ha=>ha.1) hα.le hc
  have hcO := HasLargeDivisorMoment.oddFibonacci hO hα.le
  have hcE := HasLargeDivisorMoment.fibonacciDoublingDifference hE hα.le hα1
  have hunit (a : ℕ) (ha : 0<a) (hca : oddFibonacciCoefficients (fibonacciOddPart A) a≠0) :
      Nat.Coprime a 4 := by
    have haA : a∈fibonacciOddPart A := by
      rw [← support_oddFibonacciCoefficients (fibonacciOddPart A) (fun n hn=>hn.2)]
      exact hca
    simpa using haA.2.coprime_two_right.pow_right 2
  have heunit (a : ℕ) (ha : 0<a) (had : Nat.Coprime a 4) :
      fibonacciDoublingDifference (fibonacciEvenPart A) a=0 := by
    exact fibonacciDoublingDifference_odd_zero _ (fun n hn=>hn.2)
      (Nat.coprime_two_right.mp (had.of_dvd_right (by norm_num : 2∣4)))
  rw [fibonacciValue_mixed_series A hα hα1 hc, sqrt_five_mul_mem_iff,
    ← adjoin_goldenRatio_eq_adjoin_sqrt_five] at hx
  have hfield : betaSeries φ (fun n : ℕ=>
      chiFour (n : ℤ)*fullDivisorSum (oddFibonacciCoefficients (fibonacciOddPart A)) n+
        (1 : ℤ)*fullDivisorSum (fibonacciDoublingDifference (fibonacciEvenPart A)) n) ∈
      IntermediateField.adjoin ℚ ({φ} : Set ℝ) := by simpa only [one_mul] using hx
  have hh := finite_unit_support_of_mixed_field goldenRatio_isPisot hα hα1 hcO hcE
    (oddFibonacciCoefficients_bound _) (fibonacciDoublingDifference_bound _)
    chiFour (fun _=>1) 4 (by norm_num) chiFour_periodic (by intro n; rfl)
    chiFour_abs_le_one (by intro n; norm_num) chiFour_unit_ne_zero hunit heunit hfield
  rwa [support_oddFibonacciCoefficients _ (fun a ha=>ha.2)] at hh

/-- Fibonacci subsums: the full original index set belongs to
the golden field exactly when its odd part is finite and its even
part differs finitely from its twofold dilation.
-/
theorem fibonacciValue_mem_iff (A : Set ℕ) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    fibonacciValue A∈IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      (fibonacciOddPart A).Finite ∧
      (fibonacciEvenPart A ∆ ((fun a=>2*a) '' fibonacciEvenPart A)).Finite := by
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  have hE := indicator_moment_mono (show fibonacciEvenPart A⊆A from fun a ha=>ha.1) hα.le hc
  have heven : fibonacciValue (fibonacciEvenPart A)∈K ↔
      (fibonacciEvenPart A ∆ ((fun a=>2*a) '' fibonacciEvenPart A)).Finite := by
    have hh := fibonacciValue_even_mem_iff (fibonacciEvenPart A) (fun a ha=>ha.2) hα hα1 hE
    change fibonacciValue (fibonacciEvenPart A)∈K ↔
      (Function.support (fibonacciDoublingDifference (fibonacciEvenPart A))).Finite at hh
    rwa [support_fibonacciDoublingDifference] at hh
  constructor
  · intro hx
    have hO := fibonacciOddPart_finite_of_field A hα hα1 hc hx
    obtain ⟨r,hr⟩ := fibonacciValue_finite_rational hO
    have hOrat : fibonacciValue (fibonacciOddPart A)∈K := by
      rw [hr]
      exact SubfieldClass.ratCast_mem K r
    have hEven : fibonacciValue (fibonacciEvenPart A)∈K := by
      have hh := K.sub_mem hx hOrat
      rwa [fibonacciValue_parity A, add_sub_cancel_left] at hh
    exact ⟨hO,heven.mp hEven⟩
  · rintro ⟨hO,hEfinite⟩
    obtain ⟨r,hr⟩ := fibonacciValue_finite_rational hO
    have hOrat : fibonacciValue (fibonacciOddPart A)∈K := by
      rw [hr]
      exact SubfieldClass.ratCast_mem K r
    rw [fibonacciValue_parity A]
    exact K.add_mem hOrat (heven.mpr hEfinite)

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.fibonacciOddPart_finite_of_field
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_mem_iff

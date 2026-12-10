import LambertDigits.Primes.Shifted.FibonacciGeneralFields
import LambertDigits.Primes.Shifted.DoublingTotal

/-! # Irrationality of every infinite Fibonacci moment subsum

For the remaining field cases the proof uses the finite signed
Lambert difference and its positive total coefficient. This is the
same conjugation obstruction as the doubling-chain argument, with
no classification of the individual doubling chains required.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators Topology goldenRatio symmDiff
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- If the original index set is infinite and its odd part is finite,
its original even part is infinite. -/
theorem fibonacciEvenPart_infinite {A : Set ℕ} (hA : A.Infinite)
    (hO : (fibonacciOddPart A).Finite) : (fibonacciEvenPart A).Infinite := by
  intro hE
  apply hA
  apply (hO.union hE).subset
  intro a ha
  rcases Nat.even_or_odd a with he|ho
  · exact Or.inr ⟨ha,he⟩
  · exact Or.inl ⟨ha,ho⟩

/-- Fibonacci subsums following `thm:pisot-large-divisors`:
every infinite original set satisfying the whole-divisor-tail moment
has an irrational Fibonacci subsum, including the exceptional cases
which belong to the golden quadratic field.
-/
theorem fibonacciValue_moment_irrational (A : Set ℕ) (hA : A.Infinite) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    Irrational (fibonacciValue A) := by
  intro hrat
  obtain ⟨r,hr⟩ := hrat
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  have hx : fibonacciValue A∈K := by
    rw [← hr]
    exact SubfieldClass.ratCast_mem K r
  obtain ⟨hO,hE⟩ := (fibonacciValue_mem_iff A hα hα1 hc).mp hx
  have hEinfinite := fibonacciEvenPart_infinite hA hO
  have hEsupport : (Function.support (fibonacciDoublingDifference (fibonacciEvenPart A))).Finite := by
    rwa [support_fibonacciDoublingDifference]
  have hi := fibonacciValue_even_finite_difference_irrational hEinfinite
    (fun a ha=>ha.2) hEsupport
  obtain ⟨rO,hrO⟩ := fibonacciValue_finite_rational hO
  have hsum : Irrational (fibonacciValue A) := by
    rw [fibonacciValue_parity A, hrO]
    exact hi.ratCast_add rO
  exact hsum ⟨r,hr⟩

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.fibonacciEvenPart_infinite
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_moment_irrational

import LambertDigits.Primes.Shifted.ShiftedConclusions

/-! # Literal prime-index notation for translated sums

The reindexing retains precisely those primes whose translated index
is positive. It is an injection for every signed integer shift.
-/

noncomputable section
open LambertDigits.Divisors
open scoped Classical BigOperators
namespace LambertDigits.Primes.Shifted

/-- The admissible original primes for an integer shift. -/
abbrev AdmissibleShiftedPrime (s : ℤ) :=
  {p : ℕ // p.Prime ∧ 0 < (p : ℤ)+s}

/-- The translated positive natural index of an admissible prime. -/
def shiftedPositiveIndex (s : ℤ) (p : AdmissibleShiftedPrime s) : ℕ+ :=
  ⟨Int.toNat ((p.val : ℤ)+s), by omega⟩

/-- The shifted positive-index set sum is exactly the printed sum over
the original primes, with no multiplicity or missing initial term. -/
theorem shifted_index_sum (s : ℤ) (f : ℕ → ℝ) :
    (∑' a : ℕ+, if (a : ℕ)∈positiveShiftedPrimes s then f (a : ℕ) else 0) =
      ∑' p : AdmissibleShiftedPrime s, f (shiftedPositiveIndex s p : ℕ) := by
  let d := shiftedPositiveIndex s
  let F : ℕ+ → ℝ := fun a=>if (a : ℕ)∈positiveShiftedPrimes s then f (a : ℕ) else 0
  have hdval (p : AdmissibleShiftedPrime s) :
      ((d p : ℕ) : ℤ)=(p.val : ℤ)+s := Int.toNat_of_nonneg p.property.2.le
  have hd : Function.Injective d := by
    intro p q hpq
    apply Subtype.ext
    have he := congrArg (fun a : ℕ+ => ((a : ℕ) : ℤ)) hpq
    rw [hdval, hdval] at he
    omega
  have hs : Function.support F ⊆ Set.range d := by
    intro a ha
    have haS : (a : ℕ)∈positiveShiftedPrimes s := by
      by_contra hn
      exact ha (by simp [F, hn])
    obtain ⟨ha0, p, hp, hap⟩ := haS
    have hp0 : 0<(p : ℤ)+s := by omega
    refine ⟨⟨p, hp, hp0⟩, ?_⟩
    apply PNat.coe_injective
    have hh := hdval ⟨p, hp, hp0⟩
    change ((d ⟨p, hp, hp0⟩ : ℕ) : ℤ)=(p : ℤ)+s at hh
    omega
  have he (p : AdmissibleShiftedPrime s) : F (d p)=f (d p : ℕ) := by
    have hm : (d p : ℕ)∈positiveShiftedPrimes s :=
      ⟨(d p).pos, p.val, p.property.1, hdval p⟩
    simp [F, hm]
  exact (hd.tsum_eq hs).symm.trans (tsum_congr he)

/-- The literal Lambert series over original primes with positive shifted index. -/
def shiftedPrimeLambertSeries (β : ℝ) (s : ℤ) : ℝ :=
  ∑' p : AdmissibleShiftedPrime s,
    (1 : ℝ)/(β^(shiftedPositiveIndex s p : ℕ)-1)

/-- The literal Fibonacci series over original primes with positive shifted index. -/
def shiftedPrimeFibonacciSeries (s : ℤ) : ℝ :=
  ∑' p : AdmissibleShiftedPrime s,
    (1 : ℝ)/Nat.fib (shiftedPositiveIndex s p : ℕ)

/-- Exact ordinary-value adapter for the public shifted-prime head. -/
theorem shiftedPrimeLambertSeries_eq (β : ℝ) (s : ℤ) :
    shiftedPrimeLambertSeries β s =
      lambertValue β (indicatorCoefficients (positiveShiftedPrimes s)) := by
  rw [lambertValue_indicator]
  exact (shifted_index_sum s (fun a => (1 : ℝ)/(β^a-1))).symm

/-- Exact Fibonacci-value adapter for the public shifted-prime head. -/
theorem shiftedPrimeFibonacciSeries_eq (s : ℤ) :
    shiftedPrimeFibonacciSeries s = fibonacciValue (positiveShiftedPrimes s) := by
  unfold fibonacciValue LambertDigits.Pisot.Twist.fibonacciPrimeSeries
  exact (shifted_index_sum s (fun a => (1 : ℝ)/Nat.fib a)).symm

#print axioms shifted_index_sum
#print axioms shiftedPrimeLambertSeries_eq
#print axioms shiftedPrimeFibonacciSeries_eq
end LambertDigits.Primes.Shifted

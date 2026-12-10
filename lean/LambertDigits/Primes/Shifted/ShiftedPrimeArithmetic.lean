import LambertDigits.Primes.Shifted.FibonacciFields
import LambertDigits.Primes.Shifted.DoublingObstruction
import Mathlib.Data.Nat.Prime.Infinite

/-! # Parity and finite corrections for translated prime indices

The sole exceptional prime is removed by a rational Fibonacci term.
All infinitude and parity assertions refer to the actual positive
translated natural indices, including negative integer shifts.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Applications.Extensions LambertDigits.Divisors
open scoped Classical BigOperators goldenRatio

namespace LambertDigits.Primes.Shifted

/-- The actual positive shifted-prime index set is infinite for every
integer shift. -/
theorem positiveShiftedPrimes_infinite (s : ℤ) : (positiveShiftedPrimes s).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N+s.natAbs+2)
  have hsn : -s ≤ (s.natAbs : ℤ) := by
    have hh : -s ≤ ((-s).natAbs : ℤ) := Int.le_natAbs
    simpa using hh
  have hs : -(s.natAbs : ℤ) ≤ s := by omega
  have hpos : 0 < (p : ℤ)+s := by omega
  let a := Int.toNat ((p : ℤ)+s)
  have ha : (a : ℤ) = (p : ℤ)+s := Int.toNat_of_nonneg hpos.le
  refine ⟨a, ⟨?_, p, hp, ha⟩, ?_⟩ <;> omega

/-- Removing the possible index arising from the unique even prime. -/
def oddPrimeShiftedPrimes (s : ℤ) : Set ℕ :=
  positiveShiftedPrimes s \ {Int.toNat (2+s)}

/-- The prime-two correction deletes at most one natural index. -/
theorem oddPrimeShiftedPrimes_infinite (s : ℤ) : (oddPrimeShiftedPrimes s).Infinite :=
  (positiveShiftedPrimes_infinite s).sdiff (Set.finite_singleton _)

/-- Each remaining shifted index comes from an odd prime. -/
theorem oddPrimeShiftedPrimes_representation {s : ℤ} {a : ℕ}
    (ha : a ∈ oddPrimeShiftedPrimes s) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (a : ℤ)=(p : ℤ)+s := by
  obtain ⟨⟨ha0, p, hp, heq⟩, hdel⟩ := ha
  have hp2 : p ≠ 2 := by
    intro h2
    apply hdel
    simp only [Set.mem_singleton_iff]
    rw [h2] at heq
    have hh := congrArg Int.toNat heq
    simpa using hh
  exact ⟨p, hp, hp.odd_of_ne_two hp2, heq⟩

/-- An even shift leaves only odd indices after the rational correction. -/
theorem oddPrimeShiftedPrimes_odd {s : ℤ} (hs : Even s) :
    ∀ a ∈ oddPrimeShiftedPrimes s, Odd a := by
  intro a ha
  obtain ⟨p, hp, ho, heq⟩ := oddPrimeShiftedPrimes_representation ha
  have hpodd : Odd (p : ℤ) := (Int.odd_coe_nat p).mpr ho
  have hh := hpodd.add_even hs
  rw [← heq] at hh
  exact (Int.odd_coe_nat a).mp hh

/-- An odd shift leaves only even indices after the rational correction. -/
theorem oddPrimeShiftedPrimes_even {s : ℤ} (hs : Odd s) :
    ∀ a ∈ oddPrimeShiftedPrimes s, Even a := by
  intro a ha
  obtain ⟨p, hp, ho, heq⟩ := oddPrimeShiftedPrimes_representation ha
  have hpodd : Odd (p : ℤ) := (Int.odd_coe_nat p).mpr ho
  have hh := hpodd.add_odd hs
  rw [← heq] at hh
  exact (Int.even_coe_nat a).mp hh

/-- Whole-tail moments pass to a smaller original index set. -/
theorem indicator_moment_mono {A B : Set ℕ} (hAB : A ⊆ B) {α : ℝ}
    (hα : 0 ≤ α) (hB : HasLargeDivisorMoment (indicatorCoefficients B) α) :
    HasLargeDivisorMoment (indicatorCoefficients A) α := by
  apply hB.of_abs_le_mul hα zero_le_one
  intro a ha
  by_cases h : a ∈ A
  · simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, h, hAB h]
  · simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, h]

/-- The literal reciprocal Fibonacci series is absolutely summable on
any set of original indices. -/
theorem fibonacciValue_summable (A : Set ℕ) :
    Summable (fun a : ℕ+ => if (a : ℕ) ∈ A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, by norm_num⟩
  have hf : Summable (fun a : ℕ+ => (1 : ℝ)/Nat.fib (a : ℕ)) := by
    simpa only [LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one, Int.cast_natCast] using
      quadraticUReciprocalSummable hp
  apply hf.norm.of_norm_bounded
  intro a
  by_cases ha : (a : ℕ) ∈ A <;> simp [ha]

/-- Deleting a single natural Fibonacci index changes the sum by an
explicit rational number, with index zero handled without a denominator convention. -/
theorem fibonacciValue_erase (A : Set ℕ) (a : ℕ) :
    fibonacciValue A = fibonacciValue (A \ {a}) +
      (if 0<a ∧ a∈A then (1 : ℝ)/Nat.fib a else 0) := by
  by_cases ha : 0<a
  · let i : ℕ+ := ⟨a, ha⟩
    have he := (fibonacciValue_summable A).tsum_eq_add_tsum_ite i
    have heq : (∑' n : ℕ+, if n=i then 0 else
        (if (n : ℕ)∈A then (1 : ℝ)/Nat.fib (n : ℕ) else 0)) =
        fibonacciValue (A \ {a}) := by
      apply tsum_congr
      intro n
      have hn : n=i ↔ (n : ℕ)=a := by
        constructor
        · intro hh; exact congrArg PNat.val hh
        · intro hh; exact PNat.coe_injective hh
      simp only [hn, fibonacciValue, fibonacciPrimeSeries, Set.mem_diff,
        Set.mem_singleton_iff]
      by_cases hna : (n : ℕ)=a <;> by_cases hnA : (n : ℕ)∈A <;> simp [hna, hnA]
    rw [heq] at he
    simpa [fibonacciValue, fibonacciPrimeSeries, i, ha, add_comm] using he
  · have ha0 : a=0 := by omega
    subst a
    simp only [lt_self_iff_false, false_and, ite_false, add_zero]
    apply tsum_congr
    intro n
    simp [fibonacciValue, fibonacciPrimeSeries, n.property.ne']

/-- A finite rational Fibonacci correction does not change membership
in the golden quadratic field. -/
theorem fibonacciValue_erase_mem_iff (A : Set ℕ) (a : ℕ) :
    fibonacciValue A ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      fibonacciValue (A \ {a}) ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  let r : ℝ := if 0<a ∧ a∈A then (1 : ℝ)/Nat.fib a else 0
  have hr : r ∈ K := by
    dsimp [r]
    split_ifs
    · exact K.div_mem K.one_mem (K.natCast_mem _)
    · exact K.zero_mem
  rw [fibonacciValue_erase A a]
  change fibonacciValue (A \ {a})+r ∈ K ↔ fibonacciValue (A \ {a})∈K
  constructor
  · intro hx
    simpa only [add_sub_cancel_right] using K.sub_mem hx hr
  · intro hx
    exact K.add_mem hx hr

/-- At zero shift the positive translated-prime set is the actual
set of all primes. -/
theorem positiveShiftedPrimes_zero : positiveShiftedPrimes 0 = {p : ℕ | p.Prime} := by
  ext a
  constructor
  · rintro ⟨ha, p, hp, heq⟩
    have : a=p := by exact_mod_cast (by simpa using heq : (a : ℤ)=(p : ℤ))
    simpa [this] using hp
  · intro ha
    exact ⟨ha.pos, a, ha, by simp⟩

#print axioms positiveShiftedPrimes_infinite
#print axioms oddPrimeShiftedPrimes_infinite
#print axioms oddPrimeShiftedPrimes_representation
#print axioms oddPrimeShiftedPrimes_odd
#print axioms oddPrimeShiftedPrimes_even
#print axioms indicator_moment_mono
#print axioms fibonacciValue_summable
#print axioms fibonacciValue_erase
#print axioms fibonacciValue_erase_mem_iff
#print axioms positiveShiftedPrimes_zero

end LambertDigits.Primes.Shifted

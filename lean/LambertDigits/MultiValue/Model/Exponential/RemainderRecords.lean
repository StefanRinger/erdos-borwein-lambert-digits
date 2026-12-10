import LambertDigits.MultiValue.Model.CoefficientFactorization

/-! # Actual remainder records with prime-class labels

The definitions replace the Boolean active label
by an optional class index and retain every class's outside-window count.
Exceptional local factors, including their values at zero, remain explicit.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Exponential

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- the unique active class of a prime, or the inactive label.
-/
def paperClassLabel (d : MultiValueData a) (p : ℕ) : Option (Fin rank) :=
  if h : p ∈ d.P₀ then some h.choose else none

/-- disjointness makes the chosen label exact.
-/
theorem paperClassLabel_of_mem (d : MultiValueData a) {p : ℕ} {b : Fin rank}
    (hb : p ∈ d.P b) : paperClassLabel d p = some b := by
  unfold paperClassLabel
  split_ifs with h
  · congr 1
    exact d.class_unique h.choose_spec hb
  · exact (h ⟨b, hb⟩).elim

/-- the inactive label is used outside the active union.
-/
theorem paperClassLabel_of_not_mem (d : MultiValueData a) {p : ℕ}
    (hp : p ∉ d.P₀) : paperClassLabel d p = none := by
  simp [paperClassLabel, hp]

/-- the first value associated with a class label.
-/
def paperClassValue (a : Fin rank → ℕ) : Option (Fin rank) → ℝ
  | none => 1
  | some b => a b

/-- every extracted first value is positive.
-/
theorem paperClassValue_pos (d : MultiValueData a) (label : Option (Fin rank)) :
    0 < paperClassValue a label := by
  cases label with
  | none => exact zero_lt_one
  | some b =>
    change (0 : ℝ) < a b
    exact_mod_cast (show 0 < a b by have := d.two_le_value b; omega)

/-- extracting the label equals extracting all
class factors; the ordinary classes are disjoint.
-/
theorem paperClassValue_eq_product (d : MultiValueData a) (p : ℕ) :
    paperClassValue a (paperClassLabel d p) =
      ∏ b : Fin rank, if p ∈ d.P b then (a b : ℝ) else 1 := by
  by_cases hp : p ∈ d.P₀
  · obtain ⟨b, hb⟩ := hp
    rw [paperClassLabel_of_mem d hb]
    change (a b : ℝ) = _
    symm
    exact_mod_cast d.first_class_product hb
  · have hnot (b : Fin rank) : p ∉ d.P b := fun hb => hp ⟨b, hb⟩
    simp [paperClassLabel_of_not_mem d hp, paperClassValue, hnot]

/-- the large prime divisors of an integer.
-/
def paperLargePrimes (D n : ℕ) : Finset ℕ :=
  n.factorization.support.filter fun p => D < p

/-- the large prime divisors with valuation at least two.
-/
def paperRepeatedPrimes (D n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => 2 ≤ n.factorization p

/-- large class primes outside their model window.
-/
def paperOutsideClassPrimes (d : MultiValueData a) (D : ℕ)
    (P : Fin rank → Finset ℕ) (b : Fin rank) (n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => p ∈ d.P b ∧ p ∉ P b

/-- the vector V, class-labelled multiset Q, and small valuations.
-/
structure PaperRestRecord (rank D : ℕ) where
  outsideClassCount : Fin rank → ℕ
  repeatedLarge : Multiset (ℕ × Option (Fin rank) × ℕ)
  smallValuations : Fin (D + 1) → ℕ
  deriving DecidableEq

/-- the genuine remainder record of an arithmetic source.
-/
def paperRestRecord (d : MultiValueData a) (D : ℕ)
    (P : Fin rank → Finset ℕ) (n : ℕ) : PaperRestRecord rank D where
  outsideClassCount := fun b => (paperOutsideClassPrimes d D P b n).card
  repeatedLarge := (paperRepeatedPrimes D n).val.map
    (fun p => (n.factorization p, paperClassLabel d p, d.G p (n.factorization p)))
  smallValuations := fun p => n.factorization (p : ℕ)

/-- the retained valuation at a small prime.
-/
def PaperRestRecord.smallValuation {D : ℕ} (w : PaperRestRecord rank D) (p : ℕ) : ℕ :=
  if hp : p ≤ D then w.smallValuations ⟨p, Nat.lt_succ_of_le hp⟩ else 0

/-- a repeated factor compensates exactly for the
first class value extracted from that prime.
-/
def paperRepeatedWeight (a : Fin rank → ℕ) (x : ℕ × Option (Fin rank) × ℕ) : ℝ :=
  (x.2.2 : ℝ) / paperClassValue a x.2.1

/-- the actual residual scalar, retaining all
exceptional values and the valuation correction of the dilation.
-/
def PaperRestRecord.value {D : ℕ} (w : PaperRestRecord rank D)
    (d : MultiValueData a) (dilation : ℕ) : ℝ :=
  (∏ b : Fin rank, (a b : ℝ) ^ w.outsideClassCount b) *
    (∏ p ∈ D.primesLE, (d.localFactor p
      (w.smallValuation p - dilation.factorization p) : ℝ)) *
      (w.repeatedLarge.map (paperRepeatedWeight a)).prod

/-- every recorded large divisor is prime.
-/
theorem paperLargePrimes_prime {D n p : ℕ} (hp : p ∈ paperLargePrimes D n) :
    p.Prime := by
  apply Nat.prime_of_mem_primeFactors
  simpa only [Nat.support_factorization] using (Finset.mem_filter.mp hp).1

/-- repeated records have valuation at least two.
-/
theorem paperRestRecord_repeated_ge_two (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) {x : ℕ × Option (Fin rank) × ℕ}
    (hx : x ∈ (paperRestRecord d D P n).repeatedLarge) : 2 ≤ x.1 := by
  dsimp only [paperRestRecord] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  exact (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).2

/-- the recorded numerical factor obeys the actual
local growth bound, uniformly in its class label.
-/
theorem paperRestRecord_repeated_value_le (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) {x : ℕ × Option (Fin rank) × ℕ}
    (hx : x ∈ (paperRestRecord d D P n).repeatedLarge) :
    (x.2.2 : ℝ) ≤ d.K ^ x.1 := by
  dsimp only [paperRestRecord] at hx
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  have hpL : p ∈ paperLargePrimes D n :=
    (Finset.mem_filter.mp (show p ∈ paperRepeatedPrimes D n from hp)).1
  have hpD : D < p := (Finset.mem_filter.mp hpL).2
  have hpS : p ∉ d.S₀ := by intro hpS; exact (not_le_of_gt hpD) (hS p hpS)
  exact d.G_growth p (paperLargePrimes_prime hpL) hpS _

/-- the record contains the original small valuation.
-/
theorem paperRestRecord_smallValuation (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n p : ℕ) (hp : p ≤ D) :
    (paperRestRecord d D P n).smallValuation p = n.factorization p := by
  simp [PaperRestRecord.smallValuation, hp, paperRestRecord]

end LambertDigits.MultiValue.Model.Exponential

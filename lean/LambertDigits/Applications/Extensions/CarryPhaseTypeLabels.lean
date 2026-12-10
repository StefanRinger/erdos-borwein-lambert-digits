
import LambertDigits.Applications.Extensions.CarryPhaseData
import LambertDigits.Binary.TypeAggregation
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary LambertDigits.Applications.Classical

/-- Paper: prop:carry-phase-d4 (Proposition D.2), local extracted exponent. -/
def d4LocalExponent (v : ℕ) : ℕ := (Nat.multichoose 4 v).factorization 2

/-- Paper: prop:carry-phase-d4 (Proposition D.2), local odd part. -/
def d4LocalUnit (v : ℕ) : ℕ := ordCompl[2] (Nat.multichoose 4 v)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), retained-type exponent. -/
def d4TypeExponent (T : LocalType) : ℕ := T.1.sum (fun _ v => d4LocalExponent v)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), retained-type odd part. -/
def d4TypeUnit (T : LocalType) : ℕ := T.1.prod (fun _ v => d4LocalUnit v)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact source phase. -/
def d4TypePhase (T : LocalType) : ℤ := ((d4TypeExponent T : ℤ) - T.2) % 2

/-- Paper: prop:carry-phase-d4 (Proposition D.2), local factors never vanish. -/
theorem d4LocalPositive (v : ℕ) : 0 < Nat.multichoose 4 v := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), first-power exponent is even. -/
theorem d4LocalExponentOne : d4LocalExponent 1 = 2 := by
  change (Nat.multichoose 4 1).factorization 2 = 2
  rw [Nat.multichoose_one_right]
  exact (Nat.factorization_pow_self (n := 2) Nat.prime_two)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), first-power unit is one. -/
theorem d4LocalUnitOne : d4LocalUnit 1 = 1 := by
  change Nat.multichoose 4 1 / 2 ^ d4LocalExponent 1 = 1
  rw [Nat.multichoose_one_right, d4LocalExponentOne]
  norm_num

/-- Paper: prop:carry-phase-d4 (Proposition D.2), odd parts multiply exactly. -/
theorem d4OddPartProduct {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ordCompl[2] (∏ i ∈ S, f i) = ∏ i ∈ S, ordCompl[2] (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [hi, Nat.ordCompl_mul, ih]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), literal prime factorization. -/
theorem d4ExponentPrimeSum (n : ℕ) (hn : 0 < n) :
    d4Exponent n = ∑ p ∈ n.factorization.support, d4LocalExponent (n.factorization p) := by
  unfold d4Exponent
  rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn]
  exact Nat.factorization_prod_apply (fun p _ => (d4LocalPositive _).ne')

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the discarded simple primes
contribute an exactly even exponent; multiplicities are retained. -/
theorem d4ExponentTypeDecomposition (n : ℕ) (hn : 0 < n) :
    d4Exponent n = d4TypeExponent (sourceType d4Data 2 n) +
      2 * ((n.factorization.support.filter (fun p => ¬2 ≤ n.factorization p)).card) := by
  rw [d4ExponentPrimeSum n hn]
  have ht : d4TypeExponent (sourceType d4Data 2 n) =
      ∑ p ∈ n.factorization.support.filter (fun p => 2 ≤ n.factorization p),
        d4LocalExponent (n.factorization p) := by
    simp only [d4TypeExponent, sourceType, d4Data, generalDataOfM,
      Finset.notMem_empty, false_or, Finsupp.sum_filter_index, Finsupp.support_filter]
  rw [ht]
  have hrest : (∑ p ∈ n.factorization.support.filter (fun p => ¬2 ≤ n.factorization p),
      d4LocalExponent (n.factorization p)) =
      2 * ((n.factorization.support.filter (fun p => ¬2 ≤ n.factorization p)).card) := by
    calc
      _ = ∑ _p ∈ n.factorization.support.filter (fun p => ¬2 ≤ n.factorization p), 2 := by
        apply sum_congr rfl
        intro p hp
        have hs := Finsupp.mem_support_iff.mp (mem_filter.mp hp).1
        have hv : n.factorization p = 1 := by have := (mem_filter.mp hp).2; omega
        rw [hv, d4LocalExponentOne]
      _ = _ := by simp [Nat.mul_comm]
  rw [← hrest]
  exact (sum_filter_add_sum_filter_not n.factorization.support
    (fun p => 2 ≤ n.factorization p) (fun p => d4LocalExponent (n.factorization p))).symm

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact positive-source
odd mark is already a function of its retained type. -/
theorem d4UnitMarkType (n : ℕ) (hn : 0 < n) :
    d4UnitMark n = d4TypeUnit (sourceType d4Data 2 n) := by
  have ht : d4TypeUnit (sourceType d4Data 2 n) =
      ∏ p ∈ n.factorization.support.filter (fun p => 2 ≤ n.factorization p),
        d4LocalUnit (n.factorization p) := by
    simp only [d4TypeUnit, sourceType, d4Data, generalDataOfM,
      Finset.notMem_empty, false_or, Finsupp.prod_filter_index, Finsupp.support_filter]
  rw [ht]
  change ordCompl[2] (orderedDivisorCount 4 n) = _
  rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn, d4OddPartProduct]
  rw [prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hv : 2 ≤ n.factorization p
  · simp only [hv, if_true, d4LocalUnit]
  · have hs := Finsupp.mem_support_iff.mp hp
    have hvone : n.factorization p = 1 := by omega
    simp only [hv, if_false, hvone]
    exact d4LocalUnitOne

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact source parity E(n)-n,
including the sign coming from n at the prime two. -/
theorem d4PhaseType (n : ℕ) (hn : 0 < n) :
    ((d4Exponent n : ℤ) - (n : ℤ)) % 2 = d4TypePhase (sourceType d4Data 2 n) := by
  rw [d4ExponentTypeDecomposition n hn]
  change (((d4TypeExponent (sourceType d4Data 2 n) +
    2 * (n.factorization.support.filter (fun p => ¬2 ≤ n.factorization p)).card : ℕ) : ℤ) -
    (n : ℤ)) % 2 = ((d4TypeExponent (sourceType d4Data 2 n) : ℤ) - (n % 2 : ℕ)) % 2
  omega

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.d4ExponentPrimeSum
#print axioms LambertDigits.Applications.Extensions.d4ExponentTypeDecomposition
#print axioms LambertDigits.Applications.Extensions.d4UnitMarkType
#print axioms LambertDigits.Applications.Extensions.d4PhaseType

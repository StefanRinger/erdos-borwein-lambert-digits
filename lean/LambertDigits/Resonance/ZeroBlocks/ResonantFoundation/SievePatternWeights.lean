import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveCoreWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveMarkedGeometry

/-! # Ordinary and extra-prime counts from the same genuine sieve weights -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant
namespace PrimePatternGeometry

variable (G : PrimePatternGeometry)

theorem marked_hasFundamentalWeights_iff (p i : ℕ) (hp : Nat.Prime p)
    (hpP : p ∉ G.primes) (hQp : Nat.Coprime G.modulus p) (ε Z : ℝ) :
    (G.markedGeometry p i hp hpP hQp).HasFundamentalWeights ε Z ↔
      G.HasFundamentalWeights ε Z := Iff.rfl

theorem extraPatternCount_upper_of_weights (N p i : ℕ) {ε Z : ℝ}
    (hp : Nat.Prime p) (hpP : p ∉ G.primes) (hQp : Nat.Coprime G.modulus p)
    (hε : 0 ≤ ε) (hZ : 0 ≤ Z) (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ q ∈ G.primes, 2 * G.shifts.card ≤ q)
    (H : G.HasFundamentalWeights ε Z) :
    (extraPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) i p : ℝ) ≤
      ((N : ℝ) / G.modulus) *
        (1 + (ε + (ε + 1) * (Real.exp G.eulerLogError - 1))) *
        (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) / p +
      Z * Real.exp ((G.shifts.card : ℝ) * ∑ q ∈ G.primes, (q : ℝ)⁻¹) := by
  let G' := G.markedGeometry p i hp hpP hQp
  have hc := G'.exactPatternCount_error_core_of_weights N hε hZ hr hlarge H
  rw [← G'.siftedCount_eq_exactPatternCount,
    G.marked_siftedCount_eq_extraPatternCount N p i hp hpP hQp] at hc
  have hu := (abs_le.mp hc).2
  change (extraPatternCount N G.modulus G.residue G.primes G.shifts
    (fun j => G.assignedCore j) i p : ℝ) -
      ((N : ℝ) / (G.modulus * p : ℕ)) *
        (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) ≤
      ((N : ℝ) / (G.modulus * p : ℕ)) *
        (ε + (ε + 1) * (Real.exp G.eulerLogError - 1)) *
        (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) +
      Z * Real.exp ((G.shifts.card : ℝ) * ∑ q ∈ G.primes, (q : ℝ)⁻¹) at hu
  push_cast at hu
  rw [div_mul_eq_div_div] at hu
  convert! (sub_le_iff_le_add.mp hu) using 1
  ring

end PrimePatternGeometry

theorem exactPatternCount_of_tuple_weights (N Q a : ℕ) (u P : Finset ℕ)
    (d : u → Finset ℕ) (hQ : 0 < Q) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : ∀ j : u, d j ⊆ P)
    (hsmall : ∀ j ∈ u, ∀ p ∈ P, j < p)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hd : ArithmeticSieveData.DisjointPattern u d) {ε Z : ℝ}
    (hε : 0 ≤ ε) (hZ : 0 ≤ Z) (hr : 1 ≤ u.card)
    (hlarge : ∀ p ∈ P, 2 * u.card ≤ p)
    (H : (primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop).HasFundamentalWeights ε Z) :
    |(exactPatternCount N Q a P u d : ℝ) -
      ((N : ℝ) / Q) * (∏ j : u, coreWeight P (d j))| ≤
      ((N : ℝ) / Q) *
        (ε + (ε + 1) * (Real.exp
          (2 * (u.card : ℝ)^2 * (∑ p ∈ P, (p : ℝ)⁻¹^2) +
           2 * (u.card : ℝ) * (∑ p ∈ tupleSelected u d, (p : ℝ)⁻¹)) - 1)) *
        (∏ j : u, coreWeight P (d j)) +
      Z * Real.exp ((u.card : ℝ) * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  have hh := (primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop).exactPatternCount_error_core_of_weights
    N hε hZ hr hlarge H
  let G := primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop
  have he : (fun j : G.shifts => G.assignedCore j) = d := by
    funext j
    exact assignedCore_primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop hd j
  have hc : exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) = exactPatternCount N Q a P u d := by
    rw [he]
    rfl
  have hm : (∏ j : G.shifts, coreWeight G.primes (G.assignedCore j)) =
      ∏ j : u, coreWeight P (d j) := by
    apply prod_congr rfl
    intro j _hj
    exact congrArg (coreWeight P) (congrFun he j)
  rw [hc, hm] at hh
  simpa only [PrimePatternGeometry.eulerLogError, primePatternOfTuple] using hh

end LambertDigits.Digits.Foundation.Resonant

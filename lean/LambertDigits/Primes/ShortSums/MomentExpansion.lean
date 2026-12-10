import LambertDigits.Primes.ShortSums.Assumptions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite expansion of a Vinogradov moment

This file uses only finite sums and cardinalities. Analytic orthogonality
is handled separately.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The frequency of a tuple is the sum of its individual frequencies. -/
def tupleFrequency {I D : Type*} {s : ℕ} (f : I → D → ℤ) (x : Fin s → I) : D → ℤ :=
  ∑ j : Fin s, f (x j)

/-- Pure finite character identity, including an empty index space. -/
theorem character_sum_power {I A : Type*} [Fintype I] [AddCommMonoid A]
    (χ : A → ℂ) (hzero : χ 0 = 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (f : I → A) (s : ℕ) :
    (∑ i : I, χ (f i)) ^ s =
      ∑ x : Fin s → I, χ (∑ j : Fin s, f (x j)) := by
  classical
  have hsum (S : Finset (Fin s)) (g : Fin s → A) :
      χ (∑ j ∈ S, g j) = ∏ j ∈ S, χ (g j) := by
    induction S using Finset.induction_on with
    | empty => simp [hzero]
    | @insert j S hj ih => simp only [sum_insert hj, prod_insert hj, hadd, ih]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  exact (hsum Finset.univ (fun j => f (x j))).symm

/-- Number of ordered tuple pairs with equal frequency. -/
def frequencyEnergy {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ((Fin s → I) × (Fin s → I))).filter
    (fun xy => tupleFrequency f xy.1 = tupleFrequency f xy.2)).card

/-- Frequencies of the classical Vinogradov system, with values 1,...,N. -/
def powerFrequency (k N : ℕ) (n : Fin N) : Fin k → ℤ :=
  fun j => ((n.val + 1 : ℕ) : ℤ) ^ (j.val + 1)

/-- Frequency equality is exactly the contract with natural-number power sums. -/
theorem tuple_frequency_power_iff {s k N : ℕ} (x y : Fin s → Fin N) :
    tupleFrequency (powerFrequency k N) x = tupleFrequency (powerFrequency k N) y ↔
      ∀ j ∈ Finset.Icc 1 k,
        (∑ i : Fin s, ((x i).val + 1) ^ j) =
          ∑ i : Fin s, ((y i).val + 1) ^ j := by
  constructor
  · intro h j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
    let a : Fin k := ⟨j - 1, by omega⟩
    have he := congrFun h a
    have hae : a.val + 1 = j := by dsimp [a]; omega
    simp only [tupleFrequency, powerFrequency, Finset.sum_apply, hae] at he
    exact_mod_cast he
  · intro h
    ext j
    have he := h (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [tupleFrequency, powerFrequency, Finset.sum_apply]
    exact_mod_cast he

/-- Exact adapter from energy counting to the counting contract fixed at the start. -/
theorem frequency_energy_power_eq (s k N : ℕ) :
    frequencyEnergy (powerFrequency k N) s = vinogradovCount s k N := by
  classical
  unfold frequencyEnergy vinogradovCount
  congr 1
  apply Finset.filter_congr
  intro xy _
  exact tuple_frequency_power_iff xy.1 xy.2

#print axioms character_sum_power
#print axioms tuple_frequency_power_iff
#print axioms frequency_energy_power_eq

end LambertDigits.Primes.ShortSums

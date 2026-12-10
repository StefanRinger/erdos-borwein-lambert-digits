import LambertDigits.Pisot.Geometry.Series
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # The active prime mass and its finite value classes

Paper: Theorem, paragraph “Scaling by the active primes”. The class
choice maximizes reciprocal mass at each individual scale; it requires
neither positive density nor a prime value independent of the scale.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

/-- The actual active primes up to the real cutoff. -/
def activePrimes (f : ℕ → ℤ) (Y : ℝ) : Finset ℕ :=
  (⌊Y⌋₊).primesLE.filter (fun p => f p ≠ 0)

/-- The scale used in the paper, including the constant two. -/
def activeMass (f : ℕ → ℤ) (Y : ℝ) : ℝ :=
  2 + ∑ p ∈ activePrimes f Y, (p : ℝ)⁻¹

/-- All possible nonzero integer prime values. -/
def primeValueAlphabet (C : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊C⌋) ⌊C⌋).erase 0

/-- The actual reciprocal mass of a value class in a finite prime set. -/
def primeValueMass (f : ℕ → ℤ) (P : Finset ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ P.filter (fun p => f p = b), (p : ℝ)⁻¹

/-- The active window, open on the left and closed on the right. -/
def activeWindowPrimes (f : ℕ → ℤ) (L U : ℝ) : Finset ℕ :=
  (⌊U⌋₊).primesLE.filter (fun p => L < (p : ℝ) ∧ f p ≠ 0)

/-- The total active window mass. -/
def activeWindowMass (f : ℕ → ℤ) (L U : ℝ) : ℝ :=
  ∑ p ∈ activeWindowPrimes f L U, (p : ℝ)⁻¹

theorem mem_prime_value_alphabet (C : ℝ) (b : ℤ) :
    b ∈ primeValueAlphabet C ↔ b ≠ 0 ∧ |(b : ℝ)| ≤ C := by
  simp only [primeValueAlphabet, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨hb, hlo, hhi⟩
    refine ⟨hb, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hloR : -(⌊C⌋ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlo
      linarith [Int.floor_le C]
    · exact (by exact_mod_cast hhi : (b : ℝ) ≤ (⌊C⌋ : ℝ)).trans (Int.floor_le C)
  · rintro ⟨hb, hbound⟩
    have hhi : b ≤ ⌊C⌋ := Int.le_floor.mpr (abs_le.mp hbound).2
    have hlo : -b ≤ ⌊C⌋ := Int.le_floor.mpr (by
      rw [Int.cast_neg]
      linarith [(abs_le.mp hbound).1])
    exact ⟨hb, by omega, hhi⟩

theorem prime_value_alphabet_nonempty {C : ℝ} (hC : 1 ≤ C) :
    (primeValueAlphabet C).Nonempty := by
  refine ⟨1, (mem_prime_value_alphabet C 1).mpr ?_⟩
  exact ⟨by norm_num, by simpa using hC⟩

theorem prime_value_mem_alphabet {f : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    {p : ℕ} (hp : p.Prime) (hfp : f p ≠ 0) :
    f p ∈ primeValueAlphabet C :=
  (mem_prime_value_alphabet C (f p)).mpr ⟨hfp, hbound p hp⟩

theorem prime_value_mass_nonneg (f : ℕ → ℤ) (P : Finset ℕ) (b : ℤ) :
    0 ≤ primeValueMass f P b := by
  exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

theorem active_mass_ge_two (f : ℕ → ℤ) (Y : ℝ) :
    2 ≤ activeMass f Y := by
  have h : 0 ≤ ∑ p ∈ activePrimes f Y, (p : ℝ)⁻¹ :=
    Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  dsimp only [activeMass]
  linarith

/-- Exact decomposition by the values f(p), with no error term. -/
theorem sum_prime_value_mass_eq {f : ℕ → ℤ} {C : ℝ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ f p ≠ 0)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) :
    (∑ b ∈ primeValueAlphabet C, primeValueMass f P b) =
      ∑ p ∈ P, (p : ℝ)⁻¹ := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun p hp => prime_value_mem_alphabet hbound (hP p hp).1 (hP p hp).2)
    (fun p : ℕ => (p : ℝ)⁻¹)

/-- A maximizer fixed at this scale carries at least the average of all
class masses. No globally fixed value b is asserted. -/
theorem exists_maximal_prime_value_mass {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ f p ≠ 0)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) :
    ∃ b ∈ primeValueAlphabet C,
      (∀ b' ∈ primeValueAlphabet C, primeValueMass f P b' ≤ primeValueMass f P b) ∧
      (∑ p ∈ P, (p : ℝ)⁻¹) ≤
        (primeValueAlphabet C).card * primeValueMass f P b := by
  obtain ⟨b, hb, hmax⟩ :=
    Finset.exists_max_image (primeValueAlphabet C) (primeValueMass f P)
      (prime_value_alphabet_nonempty hC)
  refine ⟨b, hb, hmax, ?_⟩
  rw [← sum_prime_value_mass_eq P hP hbound]
  calc
    (∑ b' ∈ primeValueAlphabet C, primeValueMass f P b') ≤
        ∑ _b' ∈ primeValueAlphabet C, primeValueMass f P b :=
      Finset.sum_le_sum hmax
    _ = (primeValueAlphabet C).card * primeValueMass f P b := by simp

#print axioms sum_prime_value_mass_eq
#print axioms exists_maximal_prime_value_mass

end LambertDigits.Pisot.Transfer

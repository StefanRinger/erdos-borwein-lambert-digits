import LambertDigits.Pisot.Transfer.ActiveModelParameter
import LambertDigits.Sieve.Endpoints

/-! # The active multicolored integer coupling

An instance of the existing uniform Lemma with the actual bilateral
offset interval, the sampling modulus, and all integer prime values. The coupling
does not involve the partition shift.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

def activeModelPrimes (f : ℕ → ℤ) (Y : ℝ) : Finset ℕ :=
  activeWindowPrimes f (activeWindowLower f Y) (activeWindowUpper f Y)

def activePrimeColor (f : ℕ → ℤ) (C : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    ↥(activeModelPrimes f Y) → ↥(primeValueAlphabet C) := fun p =>
  ⟨f p.val, prime_value_mem_alphabet hbound
    (Nat.prime_of_mem_primesLE (mem_filter.mp p.property).1)
    (mem_filter.mp p.property).2.2⟩

theorem active_prime_color_val (f : ℕ → ℤ) (C : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (p : ↥(activeModelPrimes f Y)) :
    (activePrimeColor f C hbound Y p).val = f p.val := rfl

/-- Each Poisson mean is exactly the reciprocal mass of its value class. -/
theorem active_color_mean_eq (f : ℕ → ℤ) (C : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (b : ↥(primeValueAlphabet C)) :
    LambertDigits.Sieve.PrimeClasses.colorMean (activeModelPrimes f Y)
      (activePrimeColor f C hbound Y) b =
      primeValueMass f (activeModelPrimes f Y) b.val := by
  unfold LambertDigits.Sieve.PrimeClasses.colorMean primeValueMass
  simp only [Subtype.ext_iff, active_prime_color_val]
  rw [Finset.sum_filter]
  simpa only [eq_comm] using
    (Finset.sum_coe_sort (activeModelPrimes f Y)
      (fun p : ℕ => if b.val = f p then (p : ℝ)⁻¹ else 0))

/-- The color chosen at the pivot actually belongs to the common alphabet. -/
def activePivotColor (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (Y : ℝ) :
    ↥(primeValueAlphabet C) :=
  ⟨activePivotValue f C hC Y,
    (maximal_prime_value_class_spec f C hC (activeModelPrimes f Y)).1⟩

theorem active_pivot_color_mean_eq (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    LambertDigits.Sieve.PrimeClasses.colorMean (activeModelPrimes f Y)
      (activePrimeColor f C hbound Y) (activePivotColor f C hC Y) =
      activeModelMass f C hC Y :=
  active_color_mean_eq f C hbound Y (activePivotColor f C hC Y)

end LambertDigits.Pisot.Transfer

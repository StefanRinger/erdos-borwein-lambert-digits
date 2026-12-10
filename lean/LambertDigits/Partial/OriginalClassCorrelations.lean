import LambertDigits.Partial.OriginalClassUnits
import LambertDigits.Partial.OriginalMarkCorrelations

/-! # Exact bridge from the paper's original residue classes to character tests

The character modulus is `c^(r*R)=(c^r)^R`.  The original zero mark
remains excluded; no positive or nonzero coefficient assumption is added.
-/

noncomputable section
open Finset Filter LambertDigits.Collision
open scoped BigOperators Classical Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the literal original
indicator appears in the normalized-character correlation input.
-/
theorem originalMarkTestEqClass {r R γ : ℕ} (hγlt : γ < (c ^ r) ^ R)
    (hγ : Nat.Coprime γ c) (θ : ℝ) (n : ℕ) :
    originalMarkTest d (originalClassUnit d r R γ hγ) θ n =
      (if originalClass d r R γ n then 1 else 0) * ePhase (θ * d.exponent n) := by
  unfold originalMarkTest
  simp only [← originalClassIffUnit d hγlt hγ n]

/-- Paper: eq:res-pair-fourier and eq:res-high-bound (Equations;
Theorem), exact correlation factorization of the original
marked source mean, with modulus one for the arithmetic progression.
-/
theorem originalPairPhaseMeanCorrelation {r R γ : ℕ}
    (hγlt : γ < (c ^ r) ^ R) (hγ : Nat.Coprime γ c)
    (b : ℕ) (u θ : ℝ) :
    originalPairPhaseMean d r R γ b u θ = ePhase (-θ * ((r : ℝ) * b)) *
      normalizedCorrelation
        (originalMarkTest d (originalClassUnit d r R γ hγ) (-θ))
        (originalMarkTest d (originalClassUnit d r R γ hγ) θ) 1 0 0 (b : ℤ) u := by
  have hsum : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (if originalClass d r R γ n ∧ originalClass d r R γ (n + b) then (1 : ℂ) else 0) *
        ePhase (θ * (((d.exponent (n + b) : ℤ) - d.exponent n - (r : ℤ) * b : ℤ) : ℝ))) =
      ePhase (-θ * ((r : ℝ) * b)) * ∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
        integerValuedExtension (originalMarkTest d (originalClassUnit d r R γ hγ) (-θ))
          ((n : ℤ) + 0) *
        integerValuedExtension (originalMarkTest d (originalClassUnit d r R γ hγ) θ)
          ((n : ℤ) + b) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
    have hnb0 : 0 < n + b := by omega
    rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
      integer_valued_extension_nat hnb0, originalMarkTestEqClass d hγlt hγ,
      originalMarkTestEqClass d hγlt hγ]
    have hp : ePhase (θ * (((d.exponent (n + b) : ℤ) - d.exponent n - (r : ℤ) * b : ℤ) : ℝ)) =
        ePhase (-θ * ((r : ℝ) * b)) * ePhase (-θ * d.exponent n) *
          ePhase (θ * d.exponent (n + b)) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1
      push_cast
      ring
    rw [hp]
    by_cases h₁ : originalClass d r R γ n <;>
      by_cases h₂ : originalClass d r R γ (n + b) <;> simp [h₁, h₂] <;> ring
  unfold originalPairPhaseMean sourcesMean
  rw [normalized_correlation_w1, hsum]
  simp only [LambertDigits.Arithmetic.Model.sample, add_zero, add_comm, mul_comm, mul_left_comm,
    mul_assoc, div_eq_mul_inv, one_mul]

end LambertDigits.Partial

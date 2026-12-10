import LambertDigits.Collision.GlobalRates
import Mathlib.Data.Int.Interval

/-! # The literal simultaneous exceptional event in Appendix

The good event uses squares of primes, the printed small-prime
saturation exponents, and the full outside Omega count. All integer
shifts of absolute value at most H are included. The real source u
is unchanged; natural conversion is used only after source positivity
is proved in the counting adapters.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic

/-- The actual natural argument of a positive signed source. -/
def signedSource (n : ℕ) (b : ℤ) : ℕ := ((n : ℤ) + b).toNat

/-- Paper: eq:res-global-bad (Equation C.9), the literal signed gaps,
including both directions and zero. -/
def paperSignedGaps (H : ℕ) : Finset ℤ := Icc (-(H : ℤ)) H

/-- Paper: eq:res-global-bad (Equation C.9), the exact three printed
good conditions at one source; the first quantifier ranges over primes. -/
def paperSourceGood (X u : ℝ) (m : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → P X < p → ¬ p ^ 2 ∣ m) ∧
  (∀ p : ℕ, p.Prime → p ≤ P X →
    ¬ p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ m) ∧
  OmegaIn (outsidePrimes X u) m ≤ w X

/-- Paper: eq:res-global-bad (Equation C.9), the same good event is
imposed simultaneously for every integer gap of absolute value at most H. -/
def paperGlobalGood (X u : ℝ) (n : ℕ) : Prop :=
  ∀ b : ℤ, b.natAbs ≤ H X → paperSourceGood X u (signedSource n b)

/-- Paper: eq:res-global-bad (Equation C.9), the actual bad source set
in the original real dyadic interval. -/
def paperGlobalBadSources (X u : ℝ) : Finset ℕ :=
  (LambertDigits.Arithmetic.Model.sample u).filter fun n => ¬ paperGlobalGood X u n

/-- Paper: eq:res-global-bad (Equation C.9), normalized arithmetic mass
of the literal simultaneous bad event, with denominator the real u. -/
def paperGlobalBadMass (X u : ℝ) : ℝ :=
  ((paperGlobalBadSources X u).card : ℝ) / u

/-- Paper: eq:res-global-bad (Equation C.9), the complement has exactly
the printed three failure alternatives. -/
theorem paperSourceBadIff (X u : ℝ) (m : ℕ) :
    ¬ paperSourceGood X u m ↔
      (∃ p : ℕ, p.Prime ∧ P X < p ∧ p ^ 2 ∣ m) ∨
      (∃ p ∈ (P X).primesLE,
        p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ m) ∨
      w X < OmegaIn (outsidePrimes X u) m := by
  simp only [paperSourceGood, not_and_or, not_forall, not_imp, not_not,
    not_le, Nat.mem_primesLE, exists_prop, and_assoc, and_left_comm, and_comm,
    or_assoc, or_left_comm, or_comm]

/-- Paper: eq:res-global-bad (Equation C.9), membership in the signed
gap set is exactly the printed absolute-value restriction. -/
theorem memPaperSignedGaps (H : ℕ) (b : ℤ) :
    b ∈ paperSignedGaps H ↔ b.natAbs ≤ H := by
  rw [paperSignedGaps, mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  exact Nat.cast_le

/-- Paper: eq:res-global-bad (Equation C.9), every literal signed gap
uses the same pointwise event. -/
theorem paperGlobalBadIff (X u : ℝ) (n : ℕ) :
    ¬ paperGlobalGood X u n ↔
      ∃ b ∈ paperSignedGaps (H X), ¬ paperSourceGood X u (signedSource n b) := by
  simp only [paperGlobalGood, not_forall, not_imp, memPaperSignedGaps, exists_prop]

/-- Paper: eq:res-global-bad (Equation C.9), the source bad mass is
nonnegative on every nonnegative real source scale. -/
theorem paperGlobalBadMassNonnegative (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ paperGlobalBadMass X u := by
  exact div_nonneg (Nat.cast_nonneg _) hu

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperSourceBadIff
#print axioms LambertDigits.Foundations.Analytic.memPaperSignedGaps
#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadIff
#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadMassNonnegative

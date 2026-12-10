import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # The actual nonzero integral ideals and their Lambert series -/

noncomputable section
open scoped BigOperators NumberField
universe u
namespace LambertDigits.Applications.Classical

/-- Actual nonzero integral ideals; the unit ideal is included. -/
abbrev NonzeroIntegralIdeal (K : Type u) [Field K] [NumberField K] :=
  {I : Ideal (𝓞 K) // I ≠ ⊥}

/-- The actual finite norm fiber, with the zero ideal excluded. -/
abbrev IdealNormFiber (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  {I : NonzeroIntegralIdeal K // Ideal.absNorm I.1 = n}

/-- The genuine ideal norm counting function r_K(n). -/
def idealNormCount (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card (IdealNormFiber K n)

/-- The paper's full divisor coefficient g_K = 1*r_K. -/
def idealDivisorCount (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  ∑ a ∈ n.divisors, idealNormCount K a

def idealDivisorCoefficients (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℤ :=
  (idealDivisorCount K n : ℤ)

/-- The literal ideal Lambert sum at its actual real argument. -/
def idealLambertValue (K : Type u) [Field K] [NumberField K] (β : ℝ) : ℝ :=
  ∑' I : NonzeroIntegralIdeal K, 1 / (β ^ Ideal.absNorm I.1 - 1)

end LambertDigits.Applications.Classical

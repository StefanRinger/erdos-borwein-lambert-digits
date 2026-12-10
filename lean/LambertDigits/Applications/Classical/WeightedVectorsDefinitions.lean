import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-! # Actual weighted exponent vectors -/

noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Classical

abbrev WeightedVectorsLE {h : ℕ} (f : Fin h → ℕ) (v : ℕ) :=
  {e : Fin h → ℕ // ∑ i, f i * e i ≤ v}

abbrev WeightedVectorsEQ {h : ℕ} (f : Fin h → ℕ) (v : ℕ) :=
  {e : Fin h → ℕ // ∑ i, f i * e i = v}

def weightedVectorCount {h : ℕ} (f : Fin h → ℕ) (v : ℕ) : ℕ :=
  Nat.card (WeightedVectorsLE f v)

def weightedExactVectorCount {h : ℕ} (f : Fin h → ℕ) (v : ℕ) : ℕ :=
  Nat.card (WeightedVectorsEQ f v)

end LambertDigits.Applications.Classical

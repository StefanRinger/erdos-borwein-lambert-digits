import LambertDigits.Applications.Classical.IdealsPrimeWeights

/-! # The actual set of completely split primes -/

noncomputable section
open scoped NumberField
universe u
namespace LambertDigits.Applications.Classical

/-- Actual unramified rational primes all of whose residue degrees are one. -/
def idealCompletelySplitPrimes (K : Type u) [Field K] [NumberField K] : Set ℕ :=
  {p | p.Prime ∧ p ∉ idealRamifiedPrimes K ∧
    ∀ P : IdealPrimesAbove K p, idealPrimeWeight K p P = 1}

/-- Concrete local equivalences, used only by the generic assembly transport lemma. -/
abbrev IdealPrimeNormEquivalences (K : Type u) [Field K] [NumberField K] :=
  ∀ (p : ℕ), p.Prime → ∀ (v : ℕ),
    IdealNormFiber K (p ^ v) ≃ WeightedVectorsEQ (idealPrimeWeights K p) v

end LambertDigits.Applications.Classical

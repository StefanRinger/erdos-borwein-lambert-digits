import LambertDigits.Resonance.ProfileAssembly
import LambertDigits.Resonance.HeightAssembly
import LambertDigits.Resonance.SplitCards
import LambertDigits.Resonance.LinearAssembly
import LambertDigits.Resonance.LinearTransfer
import LambertDigits.Resonance.ColourAssembly

/-! # Profiles on the resonant lattice and additive Lambert weights -/

noncomputable section
open Filter
namespace LambertDigits.Resonance
open LambertDigits.Resonance.Lattice WeightedLambert ZeroBlocks
open LambertDigits.Normality.Divergence
open LambertDigits.Digits.Foundation.BinaryObstruction

/-- Exact-height exchange for a profile, and conditional splitting for a subset of primes.
The final clause permits changes off the squarefree integers in the uniform class. -/
theorem profiles_on_lattice :
    ∀ {c r t : ℕ}, 2 ≤ c → 1 ≤ r → 1 ≤ t → ∀ {δ : ℝ}, 0 < δ →
      (∀ (d : MStarDataDiv (c ^ t)) {g : ℕ → ℤ},
        (∀ n : ℕ, 0 < n → g n = d.coeff n) →
        ProfileAndSplit d.P₀ g δ (fun _ v => IsNormal (c ^ r) (seriesValue (c ^ r) v))) ∧
      (∀ {g : ℕ → ℤ}, IsM (c ^ t) g →
        ProfileAndSplit {p : ℕ | p.Prime} g δ
          (fun Q v => ∀ u : ℕ → ℤ, Extension Q v u →
            IsNormal (c ^ r) (seriesValue (c ^ r) u))) :=
  profiles_of_cards profileCards splitCards

/-- Normality of the two weighted Lambert series and of the prime subseries
under either reciprocal mass hypothesis, including the primes congruent to one modulo four. -/
theorem lattice_lambert :
    ∀ B : ℕ, 2 ≤ B →
      IsNormal B (weighted B ArithmeticFunction.cardFactors) ∧
      IsNormal B (weighted B ArithmeticFunction.cardDistinctFactors) ∧
      weighted B ArithmeticFunction.cardDistinctFactors = primeSum B {p : ℕ | p.Prime} ∧
      (∀ Q : Set ℕ, (∀ p ∈ Q, Nat.Prime p) → positiveMass Q ∨ twoSidedMass Q →
        IsNormal B (primeSum B Q)) ∧
      twoSidedMass {p : ℕ | p.Prime ∧ p % 4 = 1} ∧
      ((∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) →
        ∀ p : ℕ, p.Prime → ¬ IsNormal B (erdosBorwein (B ^ p))) :=
  Linear.all_bases (@profiles_on_lattice) positiveCards Linear.linearCards

#print axioms profiles_on_lattice
#print axioms lattice_lambert

end LambertDigits.Resonance

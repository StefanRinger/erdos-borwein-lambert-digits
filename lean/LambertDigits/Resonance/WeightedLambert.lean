import LambertDigits.Resonance.WeightedSeries
import LambertDigits.Resonance.WeightedMass
import LambertDigits.Resonance.WeightedExtension

/-! # Lambert series with additive weights -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.WeightedLambert
open LambertDigits.Resonance.Lattice ZeroBlocks Digits.Foundation.BinaryObstruction

/-- The joint assertion of the corollary, including the residue-class example. -/
def conclusion (B : ℕ) : Prop :=
  IsNormal B (weighted B ArithmeticFunction.cardFactors) ∧
  IsNormal B (weighted B ArithmeticFunction.cardDistinctFactors) ∧
  weighted B ArithmeticFunction.cardDistinctFactors = primeSum B {p : ℕ | p.Prime} ∧
  (∀ Q : Set ℕ, (∀ p ∈ Q, Nat.Prime p) → twoSidedMass Q → IsNormal B (primeSum B Q)) ∧
  twoSidedMass {p : ℕ | p.Prime ∧ p % 4 = 1} ∧
  (∀ p : ℕ, p.Prime → ¬ IsNormal B (erdosBorwein (B ^ p)))

/-- The precise quantified statement for powers of two. -/
def latticeLambertStatement : Prop :=
  ∀ B : ℕ, 2 ≤ B → (∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) → conclusion B

/-- The uniform branch of the lattice proposition suffices, even for Ω. -/
theorem normal_doubled (h : ProfilesOnLattice) {r : ℕ} (hr : 1 ≤ r) :
    IsNormal (2 ^ r) (2 * weighted (2 ^ r) ArithmeticFunction.cardFactors) ∧
    IsNormal (2 ^ r) (2 * weighted (2 ^ r) ArithmeticFunction.cardDistinctFactors) ∧
    (∀ Q : Set ℕ, (∀ p ∈ Q, Nat.Prime p) → twoSidedMass Q →
      IsNormal (2 ^ r) (2 * primeSum (2 ^ r) Q)) := by
  have hB : 2 ≤ 2 ^ r := le_self_pow (by decide : 1 ≤ (2 : ℕ)) (by omega : r ≠ 0)
  have htau : IsM (2 ^ 1) tauCoefficients := by simpa only [pow_one] using tauCoefficients_isM
  have hmain := ((h (by decide : 2 ≤ (2 : ℕ)) hr (by decide : 1 ≤ (1 : ℕ))
    (by norm_num : (0 : ℝ) < 1 / 2)).2 htau)
  refine ⟨?_, ?_, ?_⟩
  · rw [doubled_weighted hB Averages.cardFactors_le_self]
    exact hmain.1 (f := ArithmeticFunction.cardFactors) (Or.inr (funext totalCount_all).symm)
      identityProfile identitySlope _ cardFactors_extension
  · rw [← distinctCount_all, doubled_weighted hB (distinctCount_le_self _)]
    exact hmain.1 (f := distinctCount {p : ℕ | p.Prime}) (Or.inl rfl)
      identityProfile identitySlope _ (distinctCount_extension _)
  · intro Q hQ hm
    obtain ⟨δ, hδ, hmass⟩ := hm
    have hsplit := ((h (by decide : 2 ≤ (2 : ℕ)) hr (by decide : 1 ≤ (1 : ℕ))
      (by positivity : 0 < δ / 2)).2 htau)
    have hsub : Q ⊆ {p : ℕ | p.Prime} := fun p hp => hQ p hp
    rw [← weighted_distinctCount_eq_primeSum hB Q hQ, doubled_weighted hB (distinctCount_le_self Q)]
    exact hsplit.2 hsub (splitMassOfLogLog hδ hmass) (f := distinctCount Q) (Or.inl rfl)
      _ (distinctCount_extension Q)

end LambertDigits.Resonance.WeightedLambert

import LambertDigits.Resonance.LinearMassTransfer
import LambertDigits.NumberFields.Words.RationalMultiplication
import LambertDigits.Pisot.Transfer.PowersOfTwo

/-! # Additive Lambert weights in all integer bases -/

noncomputable section
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence
open LambertDigits.Digits.Foundation.BinaryObstruction
open LambertDigits.Resonance.WeightedLambert ZeroBlocks
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Pisot.Transfer (multiplicativelyIndependent_two_iff isPositivePowerOfTwo_natCast_iff)

/-- Both counts use the same two labels, also when the second label is empty. -/
private theorem weighted_normal (hl : LinearCards) {B : ℕ} (hB : 2 ≤ B)
    (hi : MultiplicativelyIndependent 2 B) {Q : Set ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p)
    (hm : positiveMass Q ∨ twoSidedMass Q) {w : ℕ → ℕ}
    (hw : ∀ n, w n ≤ n) (hf : IsCountOn Q w)
    (he : Extension Q (fun n => (w n : ℤ) * tauCoefficients n) (coefficient w)) :
    IsNormal B (weighted B w) := by
  have hd : IsNormal B (2 * weighted B w) := by
    rw [doubled_weighted hB hw]
    obtain ⟨a,ha⟩ := tauCoefficients_isM
    let d := MStarDataDiv.ofMertens a.toStar
    have ht : ∀ n, 0 < n → tauCoefficients n = d.coeff n := by
      intro n hn
      rw [ha n hn, ← MData.toStar_coeff]
      rfl
    have hsub : Q ⊆ d.P₀ := fun p hp => hQ p hp
    have ho : d.P₀ = {p : ℕ | p.Prime} → OtherClass (twoLabelData d hsub) 0 :=
      fun _ => Or.inr ⟨1, fun _ hp => ⟨fun h => ⟨hp,h⟩, fun h => h.2⟩⟩
    apply compatible_normal d (twoLabelData d hsub) 0 (twoClasses_active hsub) rfl ho hB
      ht hf identityProfile (Or.inr ⟨rfl,he⟩)
    intro e hP
    exact cards_of_mass hl hB hi e ((congrArg activePrimes hP).trans (twoClasses_active hsub))
      (by rw [hP]; exact hm)
  have h := NumberFields.Words.normal_rational_mul hB hd (1 / 2) (by norm_num)
  rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] at h

/-- The resonant case supplies the obstruction for each individual term.
The independent case uses the lower bound for the marked class alone. -/
theorem all_bases (h : ProfilesOnLattice) (hp : PositiveCards) (hl : LinearCards) :
    ∀ B : ℕ, 2 ≤ B →
      IsNormal B (weighted B ArithmeticFunction.cardFactors) ∧
      IsNormal B (weighted B ArithmeticFunction.cardDistinctFactors) ∧
      weighted B ArithmeticFunction.cardDistinctFactors = primeSum B {p : ℕ | p.Prime} ∧
      (∀ Q : Set ℕ, (∀ p ∈ Q, Nat.Prime p) → positiveMass Q ∨ twoSidedMass Q →
        IsNormal B (primeSum B Q)) ∧
      twoSidedMass {p : ℕ | p.Prime ∧ p % 4 = 1} ∧
      ((∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) →
        ∀ p : ℕ, p.Prime → ¬ IsNormal B (erdosBorwein (B ^ p))) := by
  intro B hB
  by_cases hpow : ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r
  · obtain ⟨hΩ,hω,he,hQ,h₄,hs⟩ := lambert_of_cards h hp B hB hpow
    exact ⟨hΩ,hω,he,hQ,h₄,fun _ => hs⟩
  have hi := (multiplicativelyIndependent_two_iff hB).mpr
    (fun hb => hpow ((isPositivePowerOfTwo_natCast_iff B).mp hb))
  have normal_distinct (Q : Set ℕ) (hq : ∀ p ∈ Q, Nat.Prime p)
      (hm : positiveMass Q ∨ twoSidedMass Q) : IsNormal B (weighted B (distinctCount Q)) :=
    weighted_normal hl hB hi hq hm (distinctCount_le_self Q) (Or.inl rfl)
      (distinctCount_extension Q)
  refine ⟨?_, ?_, weighted_cardDistinctFactors_eq_primeSum hB, ?_, modFour_twoSidedMass,
    fun hb => (hpow hb).elim⟩
  · exact weighted_normal hl hB hi (fun _ hp => hp) (Or.inl positive_all)
      Averages.cardFactors_le_self (Or.inr (funext totalCount_all).symm) cardFactors_extension
  · rw [← distinctCount_all]
    exact normal_distinct _ (fun _ hp => hp) (Or.inl positive_all)
  · intro Q hq hm
    rw [← weighted_distinctCount_eq_primeSum hB Q hq]
    exact normal_distinct Q hq hm

end LambertDigits.Resonance.Lattice.Linear

#print axioms LambertDigits.Resonance.Lattice.Linear.all_bases

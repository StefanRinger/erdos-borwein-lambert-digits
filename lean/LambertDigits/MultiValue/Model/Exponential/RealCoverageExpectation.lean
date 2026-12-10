import LambertDigits.MultiValue.Model.Exponential.RealCoverageFinite
import LambertDigits.Resonance.Geometry.Converse.CoverageExpectation

/-! # Expected coverage for complete Poisson cards

finite-card coverage is transferred through the
actual source marginal. The arithmetic membership mask may depend on the
whole coupled sample, including the complete remainder vector.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

variable {Ω X ι β Card : Type*} [DecidableEq ι] [DecidableEq β]

theorem cardActivePivotCount_le (S : Finset ι) (q : ι → Card) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) (τ : ℝ) :
    cardActivePivotCount S q I bottom reserve τ ≤ I.card := by
  unfold cardActivePivotCount
  split_ifs
  · exact card_filter_le _ _
  · exact Nat.zero_le _

/-- Exact expectation inequality on the coupled sample itself. -/
theorem card_bottom_reserve_coverage_expectation
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (S : Finset ι) (M : Ω → Finset ι) (q : Ω → ι → Card) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤
      (∑' ω, p ω * (cardActivePivotCount (M ω) (q ω) I bottom reserve τ : ℝ)) +
      (∑ i ∈ I, weightedEventMass p {ω | ¬∃ j ∈ S, q ω j ∈ bottom i}) +
      (I.card : ℝ) * weightedEventMass p
        {ω | ((cardReserveSites S (q ω) reserve).card : ℝ) < 2 * τ} +
      (1 + (I.card : ℝ) / τ) *
        (∑ j ∈ S, weightedEventMass p {ω | j ∉ M ω}) := by
  let P := fun ω => cardActivePivotCount (M ω) (q ω) I bottom reserve τ
  let E := fun ω => cardEmptyBottoms S (q ω) I bottom
  let F := fun ω => S \ M ω
  let B : Set Ω := {ω | ((cardReserveSites S (q ω) reserve).card : ℝ) < 2 * τ}
  have hP := coverage_summable_bounded_nat hp hs.summable P I.card
    (fun ω => cardActivePivotCount_le _ _ _ _ _ _)
  have hE := coverage_hasSum_card p hs.summable I E
    (fun ω => filter_subset _ _)
  have hF := coverage_hasSum_card p hs.summable S F (fun ω => sdiff_subset)
  have hB := (hs.summable.indicator B).hasSum
  have hsum := ((hP.hasSum.add hE).add (hB.mul_left (I.card : ℝ))).add
    (hF.mul_left (1 + (I.card : ℝ) / τ))
  have hleft := hs.mul_right (I.card : ℝ)
  have hineq : ∀ ω, p ω * (I.card : ℝ) ≤
      p ω * (P ω : ℝ) + p ω * ((E ω).card : ℝ) + (I.card : ℝ) * B.indicator p ω +
        (1 + (I.card : ℝ) / τ) * (p ω * ((F ω).card : ℝ)) := by
    intro ω
    have h := mul_le_mul_of_nonneg_left
      (card_bottom_reserve_coverage_pointwise S (M ω) (q ω) I bottom reserve hτ hdisjoint) (hp ω)
    dsimp only [P, E, F, B]
    by_cases hb : ((cardReserveSites S (q ω) reserve).card : ℝ) < 2 * τ
    · simpa [Set.indicator, hb, mul_add, mul_assoc, mul_comm, mul_left_comm] using h
    · simpa [Set.indicator, hb, mul_add, mul_assoc, mul_comm, mul_left_comm] using h
  have h := Summable.tsum_le_tsum hineq hleft.summable hsum.summable
  rw [hleft.tsum_eq, hsum.tsum_eq, one_mul] at h
  have hEi : (∑ i ∈ I, weightedEventMass p {ω | i ∈ E ω}) =
      ∑ i ∈ I, weightedEventMass p {ω | ¬∃ j ∈ S, q ω j ∈ bottom i} := by
    apply sum_congr rfl
    intro i hi
    congr 1
    ext ω
    simp only [E, cardEmptyBottoms, mem_filter, hi, true_and, Set.mem_setOf_eq]
  have hFi : (∑ j ∈ S, weightedEventMass p {ω | j ∈ F ω}) =
      ∑ j ∈ S, weightedEventMass p {ω | j ∉ M ω} := by
    apply sum_congr rfl
    intro j hj
    congr 1
    ext ω
    simp only [F, mem_sdiff, hj, true_and, Set.mem_setOf_eq]
  rw [hEi, hFi] at h
  exact h

/-- Reference events are substituted only through the true Z marginal;
the membership mask is kept under the original coupled law. -/
theorem card_bottom_reserve_coverage_coupled
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (reference : X → ℝ) (Z : Ω → X)
    (hmarginal : ∀ x, weightedPushforward p Z x = reference x)
    (S : Finset ι) (M : Ω → Finset ι) (q : X → ι → Card) (I : Finset β)
    (bottom : β → Set Card) (reserve : Set Card) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤
      (∑' ω, p ω * (cardActivePivotCount (M ω) (q (Z ω)) I bottom reserve τ : ℝ)) +
      (∑ i ∈ I, weightedEventMass reference {x | ¬∃ j ∈ S, q x j ∈ bottom i}) +
      (I.card : ℝ) * weightedEventMass reference
        {x | ((cardReserveSites S (q x) reserve).card : ℝ) < 2 * τ} +
      (1 + (I.card : ℝ) / τ) *
        (∑ j ∈ S, weightedEventMass p {ω | j ∉ M ω}) := by
  have h := card_bottom_reserve_coverage_expectation hp hs S M (fun ω => q (Z ω))
    I bottom reserve hτ hdisjoint
  have hm (E : Set X) : weightedEventMass p (Z ⁻¹' E) = weightedEventMass reference E := by
    rw [← weightedEventMass_pushforward hs.summable Z]
    exact congrArg (fun w => weightedEventMass w E) (funext hmarginal)
  have hbottom (i : β) : weightedEventMass p {ω | ¬∃ j ∈ S, q (Z ω) j ∈ bottom i} =
      weightedEventMass reference {x | ¬∃ j ∈ S, q x j ∈ bottom i} :=
    hm {x | ¬∃ j ∈ S, q x j ∈ bottom i}
  have hreserve : weightedEventMass p
      {ω | ((cardReserveSites S (q (Z ω)) reserve).card : ℝ) < 2 * τ} =
      weightedEventMass reference {x | ((cardReserveSites S (q x) reserve).card : ℝ) < 2 * τ} :=
    hm {x | ((cardReserveSites S (q x) reserve).card : ℝ) < 2 * τ}
  simp only [hbottom, hreserve] at h
  exact h

#print axioms card_bottom_reserve_coverage_coupled

end LambertDigits.MultiValue.Model.Exponential

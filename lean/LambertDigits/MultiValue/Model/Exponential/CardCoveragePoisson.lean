import LambertDigits.MultiValue.Model.Exponential.RealCoverageExpectation
import LambertDigits.MultiValue.Model.Exponential.PoissonVectorOccupancy

/-! # Complete-card coverage under the actual coupled Poisson vector

full-card events at distinct sites are independent
under the reference law, whereas the arithmetic mask is kept under the
original coupling. This finite theorem is uniform in the source alphabet.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {Ω Site Class Card Bottom : Type*}
  [Fintype Site] [DecidableEq Site] [Fintype Class] [DecidableEq Bottom]

/-- A card uses every class coordinate at one physical site. -/
def poissonModelCards (cards : Site → (Class → ℕ) → Card)
    (x : Site × Class → ℕ) (u : Site) : Card := cards u (fun b => x (u, b))

/-- The two genuine reference losses, derived from complete-vector
Poisson independence and lower masses of the actual card events. -/
theorem poisson_card_model_losses {mean : Class → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (cards : Site → (Class → ℕ) → Card) (S : Finset Site) (I : Finset Bottom)
    (bottom : Bottom → Set Card) (reserve : Set Card)
    {bottomMass reserveMass threshold : ℝ} (hthreshold : 0 < threshold)
    (hreserveSize : 4 * threshold ≤ (S.card : ℝ) * reserveMass)
    (hbottom : ∀ i ∈ I, ∀ u ∈ S, bottomMass ≤
      weightedEventMass (poissonProductWeight mean) {z | cards u z ∈ bottom i})
    (hreserve : ∀ u ∈ S, reserveMass ≤
      weightedEventMass (poissonProductWeight mean) {z | cards u z ∈ reserve}) :
    (∀ i ∈ I, weightedEventMass
        (poissonProductWeight (fun tb : Site × Class => mean tb.2))
        {x | ¬∃ u ∈ S, poissonModelCards cards x u ∈ bottom i} ≤
      Real.exp (-((S.card : ℝ) * bottomMass))) ∧
    weightedEventMass (poissonProductWeight (fun tb : Site × Class => mean tb.2))
      {x | ((cardReserveSites S (poissonModelCards cards x) reserve).card : ℝ) <
        2 * threshold} ≤ 4 / ((S.card : ℝ) * reserveMass) := by
  constructor
  · intro i hi
    let E : Site → Set (Class → ℕ) := fun u => {z | cards u z ∈ bottom i}
    have hsum : (S.card : ℝ) * bottomMass ≤
        ∑ u ∈ S, weightedEventMass (poissonProductWeight mean) (E u) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (fun u hu => hbottom i hi u hu)
    have h := poisson_vector_noHit_on_sites hmean S E
    have hevent : {x : Site × Class → ℕ | ∀ u ∈ S, (fun b => x (u, b)) ∉ E u} =
        {x | ¬∃ u ∈ S, poissonModelCards cards x u ∈ bottom i} := by
      ext x
      simp only [E, poissonModelCards, Set.mem_setOf_eq, not_exists, not_and]
    rw [hevent] at h
    exact h.trans (Real.exp_le_exp.mpr (neg_le_neg hsum))
  · let E : Site → Set (Class → ℕ) := fun u => {z | cards u z ∈ reserve}
    have hsum : (S.card : ℝ) * reserveMass ≤
        ∑ u ∈ S, weightedEventMass (poissonProductWeight mean) (E u) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hreserve
    have h := poisson_vector_reserve_failure hmean hthreshold S E
      (hreserveSize.trans hsum)
    have hdenom : 0 < (S.card : ℝ) * reserveMass := by linarith
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) hdenom hsum)

/-- quantitative coverage for actual complete
cards. The only mask input is its original marginal failure bound;
no independence from the Poisson source or the remainder is assumed.
-/
theorem poisson_card_coverage_from_local_masses {mean : Class → ℝ}
    (hmean : ∀ b, 0 ≤ mean b)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (Z : Ω → Site × Class → ℕ)
    (hmarginal : ∀ x, weightedPushforward p Z x =
      poissonProductWeight (fun tb : Site × Class => mean tb.2) x)
    (cards : Site → (Class → ℕ) → Card) (S : Finset Site) (M : Ω → Finset Site)
    (I : Finset Bottom) (bottom : Bottom → Set Card) (reserve : Set Card)
    {bottomMass reserveMass threshold pout : ℝ} (hthreshold : 0 < threshold)
    (hreserveSize : 4 * threshold ≤ (S.card : ℝ) * reserveMass)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j))
    (hbottom : ∀ i ∈ I, ∀ u ∈ S, bottomMass ≤
      weightedEventMass (poissonProductWeight mean) {z | cards u z ∈ bottom i})
    (hreserve : ∀ u ∈ S, reserveMass ≤
      weightedEventMass (poissonProductWeight mean) {z | cards u z ∈ reserve})
    (hmask : ∀ u ∈ S, weightedEventMass p {ω | u ∉ M ω} ≤ pout) :
    (I.card : ℝ) * (1 - Real.exp (-((S.card : ℝ) * bottomMass)) -
        4 / ((S.card : ℝ) * reserveMass)) -
      (1 + (I.card : ℝ) / threshold) * (S.card : ℝ) * pout ≤
      ∑' ω, p ω * (cardActivePivotCount (M ω) (poissonModelCards cards (Z ω))
        I bottom reserve threshold : ℝ) := by
  have h := card_bottom_reserve_coverage_coupled hp hs
    (poissonProductWeight (fun tb : Site × Class => mean tb.2)) Z hmarginal
    S M (poissonModelCards cards) I bottom reserve hthreshold hdisjoint
  obtain ⟨hb, hr⟩ := poisson_card_model_losses hmean cards S I bottom reserve
    hthreshold hreserveSize hbottom hreserve
  have hbsum := sum_le_sum hb
  simp only [sum_const, nsmul_eq_mul] at hbsum
  have hr' := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg I.card : (0 : ℝ) ≤ I.card)
  have hmsum := sum_le_sum hmask
  simp only [sum_const, nsmul_eq_mul] at hmsum
  have hcoef : 0 ≤ 1 + (I.card : ℝ) / threshold := by positivity
  have hm' := mul_le_mul_of_nonneg_left hmsum hcoef
  nlinarith

#print axioms poisson_card_model_losses
#print axioms poisson_card_coverage_from_local_masses

end LambertDigits.MultiValue.Model.Exponential

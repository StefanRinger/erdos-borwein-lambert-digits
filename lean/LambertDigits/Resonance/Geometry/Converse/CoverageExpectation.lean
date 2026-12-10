import LambertDigits.Resonance.Geometry.Converse.CoverageFinite
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables

/-!
# Coverage under any coupling with the full reference source

Only the reference marginal of Z is used. The retained member set may
depend on all of the same sample, including the entire remainder W.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

variable {Ω X ι β : Type*} [DecidableEq ι] [DecidableEq β]

theorem coverage_summable_bounded_nat {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hs : Summable p) (f : Ω → ℕ) (C : ℕ) (hf : ∀ ω, f ω ≤ C) :
    Summable (fun ω => p ω * (f ω : ℝ)) := by
  apply (hs.mul_right (C : ℝ)).of_norm_bounded
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp ω) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf ω) (hp ω)

/-- Finite Fubini for the actual random subset, with no probabilistic input. -/
theorem coverage_hasSum_card (p : Ω → ℝ) (hs : Summable p)
    (J : Finset ι) (R : Ω → Finset ι) (hR : ∀ ω, R ω ⊆ J) :
    HasSum (fun ω => p ω * ((R ω).card : ℝ))
      (∑ i ∈ J, weightedEventMass p {ω | i ∈ R ω}) := by
  have hpoint : ∀ ω, p ω * ((R ω).card : ℝ) =
      ∑ i ∈ J, ({ω | i ∈ R ω}.indicator p) ω := by
    intro ω
    have hfilter : J.filter (fun i => i ∈ R ω) = R ω := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hR ω h, h⟩⟩
    simp only [Set.indicator_apply, Set.mem_setOf_eq, ← sum_filter]
    rw [hfilter, sum_const, nsmul_eq_mul]
    ring
  have hsum : Summable (fun ω => ∑ i ∈ J, ({ω | i ∈ R ω}.indicator p) ω) :=
    summable_sum (fun i hi => hs.indicator _)
  have heq : (∑' ω, ∑ i ∈ J, ({ω | i ∈ R ω}.indicator p) ω) =
      ∑ i ∈ J, weightedEventMass p {ω | i ∈ R ω} :=
    Summable.tsum_finsetSum (fun i hi => hs.indicator _)
  rw [← heq]
  convert hsum.hasSum using 1
  exact funext hpoint

theorem activePivotCount_le (S : Finset ι) (q : ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) (reserve : Finset ℤ) (τ : ℝ) :
    activePivotCount S q I bottom reserve τ ≤ I.card := by
  unfold activePivotCount
  split_ifs
  · exact card_filter_le _ _
  · exact Nat.zero_le _

/-- Exact expectation inequality on the coupled sample itself. -/
theorem bottom_reserve_coverage_expectation
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (S : Finset ι) (M : Ω → Finset ι) (q : Ω → ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) (reserve : Finset ℤ) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤
      (∑' ω, p ω * (activePivotCount (M ω) (q ω) I bottom reserve τ : ℝ)) +
      (∑ i ∈ I, weightedEventMass p {ω | ¬∃ j ∈ S, q ω j ∈ bottom i}) +
      (I.card : ℝ) * weightedEventMass p
        {ω | ((reserveSites S (q ω) reserve).card : ℝ) < 2 * τ} +
      (1 + (I.card : ℝ) / τ) *
        (∑ j ∈ S, weightedEventMass p {ω | j ∉ M ω}) := by
  let P := fun ω => activePivotCount (M ω) (q ω) I bottom reserve τ
  let E := fun ω => emptyBottoms S (q ω) I bottom
  let F := fun ω => S \ M ω
  let B : Set Ω := {ω | ((reserveSites S (q ω) reserve).card : ℝ) < 2 * τ}
  have hP := coverage_summable_bounded_nat hp hs.summable P I.card
    (fun ω => activePivotCount_le _ _ _ _ _ _)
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
      (bottom_reserve_coverage_pointwise S (M ω) (q ω) I bottom reserve hτ hdisjoint) (hp ω)
    dsimp only [P, E, F, B]
    by_cases hb : ((reserveSites S (q ω) reserve).card : ℝ) < 2 * τ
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
    simp only [E, emptyBottoms, mem_filter, hi, true_and, Set.mem_setOf_eq]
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
theorem bottom_reserve_coverage_coupled
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (reference : X → ℝ) (Z : Ω → X)
    (hmarginal : ∀ x, weightedPushforward p Z x = reference x)
    (S : Finset ι) (M : Ω → Finset ι) (q : X → ι → ℤ) (I : Finset β)
    (bottom : β → Finset ℤ) (reserve : Finset ℤ) {τ : ℝ} (hτ : 0 < τ)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (bottom i) (bottom j)) :
    (I.card : ℝ) ≤
      (∑' ω, p ω * (activePivotCount (M ω) (q (Z ω)) I bottom reserve τ : ℝ)) +
      (∑ i ∈ I, weightedEventMass reference {x | ¬∃ j ∈ S, q x j ∈ bottom i}) +
      (I.card : ℝ) * weightedEventMass reference
        {x | ((reserveSites S (q x) reserve).card : ℝ) < 2 * τ} +
      (1 + (I.card : ℝ) / τ) *
        (∑ j ∈ S, weightedEventMass p {ω | j ∉ M ω}) := by
  have h := bottom_reserve_coverage_expectation hp hs S M (fun ω => q (Z ω))
    I bottom reserve hτ hdisjoint
  have hm (E : Set X) : weightedEventMass p (Z ⁻¹' E) = weightedEventMass reference E := by
    rw [← weightedEventMass_pushforward hs.summable Z]
    exact congrArg (fun w => weightedEventMass w E) (funext hmarginal)
  have hbottom (i : β) : weightedEventMass p {ω | ¬∃ j ∈ S, q (Z ω) j ∈ bottom i} =
      weightedEventMass reference {x | ¬∃ j ∈ S, q x j ∈ bottom i} :=
    hm {x | ¬∃ j ∈ S, q x j ∈ bottom i}
  have hreserve : weightedEventMass p
      {ω | ((reserveSites S (q (Z ω)) reserve).card : ℝ) < 2 * τ} =
      weightedEventMass reference {x | ((reserveSites S (q x) reserve).card : ℝ) < 2 * τ} :=
    hm {x | ((reserveSites S (q x) reserve).card : ℝ) < 2 * τ}
  simp only [hbottom, hreserve] at h
  exact h

#print axioms bottom_reserve_coverage_coupled

end LambertDigits.Resonance.Geometry.Converse

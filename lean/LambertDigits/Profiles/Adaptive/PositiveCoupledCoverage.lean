import LambertDigits.Profiles.Adaptive.PositiveFiberTransportRecords

/-! Selective actual coupled coverage with arbitrary dependent rest tests. -/
noncomputable section
open Finset Real Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCoverage
open LambertDigits.Foundations.Entropy
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
def retainedCandidateCount (μ χ : ℝ) (K : Finset I) (z : I → ℕ) (E : I → Prop) : ℕ :=
  (K.filter (fun i => z i ∈ poissonCentral μ χ ∧ E i)).card

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
def restFailureCount (K : Finset I) (E : I → Prop) : ℕ :=
  (K.filter (fun i => ¬ E i)).card

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem centralCountLeRetainedAddLost (μ χ : ℝ) (K : Finset I)
    (z : I → ℕ) (E : I → Prop) :
    retainedCount μ χ K z ≤ retainedCandidateCount μ χ K z E + restFailureCount K E := by
  have hsub : K.filter (fun i => z i ∈ poissonCentral μ χ) ⊆
      K.filter (fun i => z i ∈ poissonCentral μ χ ∧ E i) ∪ K.filter (fun i => ¬ E i) := by
    intro i hi
    obtain ⟨hi, hz⟩ := mem_filter.mp hi
    by_cases he : E i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi, hz, he⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi, he⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem filterCountHasSum {Ω : Type*} (p : Ω → ℝ) (hs : HasSum p 1)
    (K : Finset I) (E : Ω → I → Prop) :
    HasSum (fun ω => p ω * ((K.filter (E ω)).card : ℝ))
      (∑ i ∈ K, weightedEventMass p {ω | E ω i}) := by
  have hi (i : I) (_hi : i ∈ K) :
      HasSum (fun ω => if E ω i then p ω else 0) (weightedEventMass p {ω | E ω i}) := by
    have hsum := hs.summable.indicator {ω | E ω i}
    have hbase : HasSum ({ω | E ω i}.indicator p)
        (weightedEventMass p {ω | E ω i}) := hsum.hasSum
    apply hbase.congr_fun
    intro ω
    simp only [Set.indicator, Set.mem_setOf_eq]
  have hsum := hasSum_sum hi
  apply hsum.congr_fun
  intro ω
  have hcount : ((K.filter (E ω)).card : ℝ) =
      ∑ i ∈ K, if E ω i then (1 : ℝ) else 0 := by simp only [sum_boole]
  rw [hcount, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases he : E ω i <;> simp [he]

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem retainedCountMeanLower {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n = poissonWeight μ n)
    (E : Ω → I → Prop) :
    (K.card : ℝ) * (1 - 1 / χ ^ 2) -
      (∑ i ∈ K, weightedEventMass p {ω | ¬ E ω i}) ≤
        ∑' ω, p ω * (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ) := by
  have hcentral := retained_count_has_sum (ν := χ) p hs Z K hZ
  have hkept : HasSum (fun ω => p ω * (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ))
      (∑ i ∈ K, weightedEventMass p {ω | Z ω i ∈ poissonCentral μ χ ∧ E ω i}) := by
    refine (filterCountHasSum p hs K
      (fun ω i => Z ω i ∈ poissonCentral μ χ ∧ E ω i)).congr_fun ?_
    intro ω
    dsimp only [retainedCandidateCount]
    apply congrArg (fun n : ℕ => p ω * (n : ℝ))
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  have hlost : HasSum (fun ω => p ω * (restFailureCount K (E ω) : ℝ))
      (∑ i ∈ K, weightedEventMass p {ω | ¬ E ω i}) := by
    refine (filterCountHasSum p hs K (fun ω i => ¬ E ω i)).congr_fun ?_
    intro ω
    dsimp only [restFailureCount]
    apply congrArg (fun n : ℕ => p ω * (n : ℝ))
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  have hpoint (ω : Ω) : p ω * (retainedCount μ χ K (Z ω) : ℝ) ≤
      p ω * (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ) +
        p ω * (restFailureCount K (E ω) : ℝ) := by
    have hc : (retainedCount μ χ K (Z ω) : ℝ) ≤
        (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ) +
          (restFailureCount K (E ω) : ℝ) := by
      exact_mod_cast centralCountLeRetainedAddLost μ χ K (Z ω) (E ω)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hc (hp ω)
  have hsum := Summable.tsum_le_tsum hpoint hcentral.summable
    (hkept.summable.add hlost.summable)
  rw [hkept.summable.tsum_add hlost.summable, hlost.tsum_eq] at hsum
  have hcentralLow := retained_count_expectation_lower p hs Z hμ hχ K hZ
  linarith

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem retainedCountMeanLowerUniform {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n = poissonWeight μ n)
    (E : Ω → I → Prop) (ε : ℝ)
    (hE : ∀ i ∈ K, weightedEventMass p {ω | ¬ E ω i} ≤ ε) :
    (K.card : ℝ) * (1 - 1 / χ ^ 2 - ε) ≤
      ∑' ω, p ω * (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ) := by
  have hbase := retainedCountMeanLower p hp hs Z hμ hχ K hZ E
  have hloss : (∑ i ∈ K, weightedEventMass p {ω | ¬ E ω i}) ≤ (K.card : ℝ) * ε := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hE
  nlinarith

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem retainedCountEqRecord (μ χ : ℝ) (K : Finset I) (z : I → ℕ) (E : I → Prop) :
    Fintype.card (hiddenCoordinate (poissonCoarseRecord μ χ (K.filter E) z)) =
      retainedCandidateCount μ χ K z E := by
  have h := (retained_count_eq_record μ χ (K.filter E) z).symm
  simpa only [hiddenCoordinate, Fintype.card_subtype, retainedCount,
    retainedCandidateCount, filter_filter, and_comm] using h

/-- Paper: prop:positive (Proposition F.32), genuine candidate coverage under an arbitrarily dependent common source.
-/
theorem recordGainMeanLower {Ω : Type*} (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ χ θ : ℝ} (hμ : 0 < μ) (hχ : 0 < χ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n = poissonWeight μ n)
    (E : Ω → I → Prop) (ε : ℝ)
    (hE : ∀ i ∈ K, weightedEventMass p {ω | ¬ E ω i} ≤ ε) :
    (K.card : ℝ) * (1 - 1 / χ ^ 2 - ε) * logb 2 (1 / θ) ≤
      ∑' ω, p ω * PositiveTower.pivotGainBits θ
        (Fintype.card (hiddenCoordinate (poissonCoarseRecord μ χ (K.filter (E ω)) (Z ω)))) := by
  have hg : 0 ≤ logb 2 (1 / θ) := by
    simpa only [PositiveTower.pivotGainBits, Nat.cast_one, one_mul] using PositiveTower.pivotGainBitsNonneg hθ hθ1 1
  have hc := retainedCountMeanLowerUniform p hp hs Z hμ hχ K hZ E ε hE
  simp_rw [retainedCountEqRecord, PositiveTower.pivotGainBits]
  have hid (ω : Ω) : p ω * ((retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ) *
      logb 2 (1 / θ)) =
        (p ω * (retainedCandidateCount μ χ K (Z ω) (E ω) : ℝ)) * logb 2 (1 / θ) := by ring
  simp_rw [hid]
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hc hg

end LambertDigits.Profiles.Adaptive.PositiveCoverage

#print axioms LambertDigits.Profiles.Adaptive.PositiveCoverage.recordGainMeanLower

import LambertDigits.Foundations.Analytic.RealCellProtocol
import LambertDigits.Resonance.Geometry.Converse.CoverageExpectation

/-! Exact expectations and finite Fubini for the literal real cell protocol.
No independence between the remainder and Poisson fields is required. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

variable {a D L J H Q : ℕ} (data : MStarDataDiv a)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J) (L0 k : ℕ) (τ : ℝ)

/-- Paper: lem:coverage (Lemma F.18), a true cell pivot count is bounded by the actual window length.
-/
theorem realCellPivotCountLeWindowLength (s : ℕ)
    (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
    (x : ↥(realCellReadWindow D J) → ℕ) {r : ℕ} {c : ℤ}
    (hr : r ∈ Ioc (D / 2) D) (hc : c ∈ paperCellNumbers angle μ L H) :
    realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr hc ≤
      cellWindowLength angle μ vbar H c := by
  refine (realCellPivotCountLeCard data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr hc).trans ?_
  have h := Finset.card_le_univ (realCellMembers data s ha hμ hv0 hvμ hH hLJ W L0 hr hc)
  simpa only [Fintype.card_fin] using h

/-- Paper: lem:coverage (Lemma F.18), a true row pivot count has an explicit finite window bound.
-/
theorem realRowPivotCountLeWindowLengths (s : ℕ)
    (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
    (x : ↥(realCellReadWindow D J) → ℕ) {r : ℕ} (hr : r ∈ Ioc (D / 2) D) :
    realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x hr ≤
      ∑ c : ↥(paperCellNumbers angle μ L H), cellWindowLength angle μ vbar H c := by
  apply Finset.sum_le_sum
  intro c hc
  exact realCellPivotCountLeWindowLength data ha hμ hv0 hvμ hH hLJ L0 k τ s W x hr c.property

variable {Ω : Fin Q → Type*}
variable (p : (s : Fin Q) → Ω s → ℝ)
variable (W : (s : Fin Q) → Ω s → (↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D))
variable (Z : (s : Fin Q) → Ω s → (↥(realCellReadWindow D J) → ℕ))

/-- Paper: lem:coverage (Lemma F.18), actual cell expectation over the original residue classes.
-/
def realProtocolCellMean (r : ↥(Ioc (D / 2) D)) (c : ↥(paperCellNumbers angle μ L H)) : ℝ :=
  uniformMean (fun s : Fin Q => ∑' ω : Ω s, p s ω *
    (realCellPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω)
      r.property c.property : ℝ))

/-- Paper: lem:coverage (Lemma F.18), actual total pivot expectation with no division by the row count.
-/
def realProtocolMeanPivotCount : ℝ :=
  uniformMean (fun s : Fin Q => ∑' ω : Ω s, p s ω *
    ∑ r : ↥(Ioc (D / 2) D),
      (realRowPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω) r.property : ℝ))

/-- Paper: lem:coverage (Lemma F.18), every actual cell count is summable under the unchanged coupling.
-/
theorem realProtocolCellSummable (s : Fin Q) (hp : ∀ ω, 0 ≤ p s ω) (hs : HasSum (p s) 1)
    (r : ↥(Ioc (D / 2) D)) (c : ↥(paperCellNumbers angle μ L H)) :
    Summable (fun ω : Ω s => p s ω *
      (realCellPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω)
        r.property c.property : ℝ)) :=
  coverage_summable_bounded_nat hp hs.summable _ (cellWindowLength angle μ vbar H c)
    (fun ω => realCellPivotCountLeWindowLength data ha hμ hv0 hvμ hH hLJ L0 k τ
      s.val (W s ω) (Z s ω) r.property c.property)

/-- Paper: lem:coverage (Lemma F.18), every actual row count is summable under the unchanged coupling.
-/
theorem realProtocolRowSummable (s : Fin Q) (hp : ∀ ω, 0 ≤ p s ω) (hs : HasSum (p s) 1)
    (r : ↥(Ioc (D / 2) D)) :
    Summable (fun ω : Ω s => p s ω *
      (realRowPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω) r.property : ℝ)) :=
  coverage_summable_bounded_nat hp hs.summable _
    (∑ c : ↥(paperCellNumbers angle μ L H), cellWindowLength angle μ vbar H c)
    (fun ω => realRowPivotCountLeWindowLengths data ha hμ hv0 hvμ hH hLJ L0 k τ
      s.val (W s ω) (Z s ω) r.property)

/-- Paper: lem:coverage (Lemma F.18), the full literal pivot count is summable without a coupling assumption.
-/
theorem realProtocolTotalSummable (s : Fin Q) (hp : ∀ ω, 0 ≤ p s ω) (hs : HasSum (p s) 1) :
    Summable (fun ω : Ω s => p s ω *
      ∑ r : ↥(Ioc (D / 2) D),
        (realRowPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω) r.property : ℝ)) := by
  simp only [mul_sum]
  exact summable_sum (fun r _ => realProtocolRowSummable data ha hμ hv0 hvμ hH hLJ L0 k τ
    p W Z s hp hs r)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual total pivot count.
-/
theorem realProtocolMeanPivotCountEqSumCells (hp : ∀ s ω, 0 ≤ p s ω)
    (hs : ∀ s, HasSum (p s) 1) :
    realProtocolMeanPivotCount data ha hμ hv0 hvμ hH hLJ L0 k τ p W Z =
      ∑ r : ↥(Ioc (D / 2) D), ∑ c : ↥(paperCellNumbers angle μ L H),
        realProtocolCellMean data ha hμ hv0 hvμ hH hLJ L0 k τ p W Z r c := by
  have hsum (s : Fin Q) :
      (∑' ω : Ω s, p s ω * ∑ r : ↥(Ioc (D / 2) D),
        (realRowPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω) r.property : ℝ)) =
      ∑ r : ↥(Ioc (D / 2) D), ∑ c : ↥(paperCellNumbers angle μ L H),
        ∑' ω : Ω s, p s ω *
          (realCellPivotCount data s.val ha hμ hv0 hvμ hH hLJ (W s ω) L0 k τ (Z s ω)
            r.property c.property : ℝ) := by
    simp only [mul_sum]
    rw [Summable.tsum_finsetSum (fun r _ => realProtocolRowSummable data ha hμ hv0 hvμ hH hLJ
      L0 k τ p W Z s (hp s) (hs s) r)]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [realRowPivotCount, Nat.cast_sum, mul_sum]
    exact Summable.tsum_finsetSum (fun c _ => realProtocolCellSummable data ha hμ hv0 hvμ hH hLJ
      L0 k τ p W Z s (hp s) (hs s) r c)
  unfold realProtocolMeanPivotCount
  simp_rw [hsum]
  rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [uniformMean_sum]
  rfl

/-- Paper: lem:coverage (Lemma F.18), each actual cell expectation is nonnegative.
-/
theorem realProtocolCellMeanNonneg (hp : ∀ s ω, 0 ≤ p s ω)
    (r : ↥(Ioc (D / 2) D)) (c : ↥(paperCellNumbers angle μ L H)) :
    0 ≤ realProtocolCellMean data ha hμ hv0 hvμ hH hLJ L0 k τ p W Z r c := by
  apply uniformMean_nonneg
  intro s
  exact tsum_nonneg (fun ω => mul_nonneg (hp s ω) (Nat.cast_nonneg _))

/-- Paper: lem:coverage (Lemma F.18), the actual full protocol expectation is nonnegative.
-/
theorem realProtocolMeanPivotCountNonneg (hp : ∀ s ω, 0 ≤ p s ω) :
    0 ≤ realProtocolMeanPivotCount data ha hμ hv0 hvμ hH hLJ L0 k τ p W Z := by
  apply uniformMean_nonneg
  intro s
  exact tsum_nonneg (fun ω => mul_nonneg (hp s ω) (Finset.sum_nonneg fun r hr => Nat.cast_nonneg _))

end
end LambertDigits.Foundations.Analytic

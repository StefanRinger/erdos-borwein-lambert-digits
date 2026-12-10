import LambertDigits.Foundations.Analytic.RealActiveCoverageConclusion
import LambertDigits.Foundations.Analytic.RealActiveCellCoverage
import LambertDigits.Foundations.Analytic.RealGlobalCoverageFinite
import LambertDigits.Foundations.Analytic.RealProtocolExpectations
import LambertDigits.Foundations.Analytic.RealCoverageWindows

/-! Complete the corresponding statement on every real active scale and under every coupling
of the genuine original Ecap field with the full Poisson field.
-/
noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Foundations.Analytic.RealCoverage
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Paper: lem:coverage (Lemma F.18), the actual unnormalized
retained-card coverage on the original real source, uniformly over every
coupling with the two full field marginals. The error depends only on the
fixed data and parameters, before the residue spaces and joint laws.
-/
theorem realActiveCoverageUnderEveryCoupling {a : ℕ} (data : MStarDataDiv a)
    {angle κ Cpad : ℝ} (hangle : 0 < angle) (hκ : 0 < κ) (hCpad : 0 ≤ Cpad) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Y : ℝ in atTop, RealActiveCoverageAt data hangle κ Cpad (ε Y) Y := by
  obtain ⟨C, hC, hcells⟩ := realActiveCellCoverageMean
  let ε : ℝ → ℝ := fun Y =>
    1 - countLower (a : ℝ) κ data.activeScale data.activeWindowMass angle C Y / angle
  have heps : Tendsto ε atTop (𝓝 0) := by
    have hh := ((activeCountLowerTendsto data hκ hangle hC).div_const angle).const_sub 1
    simpa only [ε, div_self hangle.ne', sub_self] using hh
  refine ⟨ε, heps, ?_⟩
  have hmean := activeMeanBounds data
  filter_upwards [hcells data, realActiveSampleAdmissible data,
    realActiveVarianceCenterLtWindowMass data,
    (cellHeightTendsto data.activeScale data.activeWindowMass data.activeScale_tendsto hmean).eventually_gt_atTop 0,
    (wordLengthTendsto data.activeScale data.activeScale_tendsto).eventually_gt_atTop 0,
    (toleranceTendsto data.activeScale data.activeScale_tendsto).eventually_gt_atTop 0,
    data.activeDilation_tendsto.eventually_gt_atTop 0,
    memberOutBoundNonnegEventually data.activeScale data.activeScale_tendsto hC,
    activeReadWindowEventually data hCpad,
    cellWindowLengthBoundsEventually data.activeScale data.activeWindowMass hangle
      data.activeScale_tendsto hmean,
    cellReserveConditionsEventually data.activeScale data.activeWindowMass hangle
      data.activeScale_tendsto hmean]
    with Y hc hN hbμ hH hL hL0 hD hpout hJsize hKbounds hreserve
  let D := data.activeDilation Y
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let L := wordLength data.activeScale Y
  let J := readLength data.activeScale Cpad Y
  let μ := data.activeWindowMass Y
  let b := realActiveVarianceCenter data Y
  let H := cellHeight data.activeWindowMass Y
  let L0 := tolerance data.activeScale Y
  let k := atomGap (a : ℝ) κ H L0
  let τ := reserveThreshold data.activeScale data.activeWindowMass angle Y
  let Row := ↥(Ioc (D / 2) D)
  let Cell := ↥(paperCellNumbers angle μ L H)
  have hμ : 0 ≤ μ := data.activeWindowMass_nonneg Y
  have hb0 : 0 ≤ b := realActiveVarianceCenterNonneg data Y
  have hLJ : L ≤ J := wordLengthLeReadLength data.activeScale Cpad Y
  refine ⟨hN, hμ, hbμ, hH, ?_⟩
  intro Ω p hp hpsum W hW Z hZ
  let score : Row → Cell → ℝ :=
    realProtocolCellMean data hangle hμ hb0 hbμ hH hLJ L0 k τ p W Z
  have hpoint (r : Row) (c : Cell) :
      cellLower (a : ℝ) κ data.activeScale data.activeWindowMass angle C b Y c.val ≤
        score r c := by
    have hrs := hreserve b c.val
    have hres : 4 * τ ≤ ((cellWindowLength angle μ b H c.val : ℝ) * roughDensity D / 2) *
        centralPoissonConstant := by
      simpa only [activeRoughnessEq] using hrs.2.2
    have hh := hc hN L J angle hangle hbμ hH hLJ hJsize L0 k τ hL0 hrs.2.1
      r.val r.property c.val c.property hrs.1 hres Ω p hp hpsum W hW Z hZ
    simpa only [cellLower, blockStep, memberOutBound, activeDilationEq,
      activeLogScaleEq, activeRoughnessEq, cellHeight, score, realProtocolCellMean,
      D, Q, L, J, μ, b, H, L0, k, τ] using hh
  have hRows : 0 < Fintype.card Row := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨D, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩⟩
    exact Nat.div_lt_self hD (by norm_num)
  have hn := globalCoverageFinite (Row := Row) (a : ℝ) κ data.activeScale
    data.activeWindowMass b hangle hμ hb0 hbμ hH hL hRows hpout
    (fun c _ => (hKbounds b c).1) score hpoint
  dsimp only [score] at hn
  rw [← realProtocolMeanPivotCountEqSumCells data hangle hμ hb0 hbμ hH hLJ L0 k τ
    p W Z hp hpsum] at hn
  have hRowsR : (0 : ℝ) < Fintype.card Row := by exact_mod_cast hRows
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnorm := (le_div_iff₀ (mul_pos hRowsR hLR)).mp hn
  change (1 - ε Y) * (Fintype.card Row : ℝ) * (L : ℝ) * angle ≤
    realProtocolMeanPivotCount data hangle hμ hb0 hbμ hH hLJ L0 k τ p W Z * (k + L0 : ℕ)
  calc
    _ = countLower (a : ℝ) κ data.activeScale data.activeWindowMass angle C Y *
        ((Fintype.card Row : ℝ) * (L : ℝ)) := by
      dsimp only [ε]
      field_simp [hangle.ne']
      <;> ring
    _ ≤ _ := hnorm

end LambertDigits.Foundations.Analytic

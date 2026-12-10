import LambertDigits.Foundations.Analytic.RealBaseOuterTargetAtoms

namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the genuine real-scale separated-target-fiber
conclusion, with original Ecap field, height protocol eta, actual P_d,
and the literal factor C*delta/rho. Arbitrary target families indexed by the original outside-count vector are retained explicitly.
-/
def RealBaseActiveOuterTargetConditionalAtomsAt {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
    (κ Cpad CT gap C Y : ℝ) : Prop :=
  let angle := realTargetLogRatio a B
  let ha := realTargetLogRatioPos data hB
  let D := data.activeDilation Y
  let μ := data.activeWindowMass Y
  let b := realActiveVarianceCenter data Y
  let L := data.activeWordLength Y
  let J := RealCoverage.readLength data.activeScale Cpad Y
  let H := poissonCellHeight μ
  let L0 := RealCoverage.tolerance data.activeScale Y
  let k := atomGap (a : ℝ) κ H L0
  let τ := RealCoverage.reserveThreshold data.activeScale data.activeWindowMass angle Y
  let T := realCellReadWindow D J
  let θ := C * cellWidth κ H / roughDensity D
  ∃ (hμ : 0 ≤ μ) (hbμ : (b : ℝ) < μ) (hH : 0 < H),
    0 < θ ∧ θ < 1 ∧
    ∀ s : ℕ, ∀ W : ↥T → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D,
      ∀ targets : RealCellOutsideCountType data s ha hμ
        (realActiveVarianceCenterNonneg data Y) hbμ hH
        (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 →
        ↥(Ioc (D / 2) D) → Set ℝ,
      (∀ outside r, SeparatedIntervalCover (targets outside r) (CT / (B : ℝ) ^ L) gap) →
      ∀ η : RealCellIndex D L H angle μ → Multiset ℤ,
      0 < weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} →
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | (∀ r, (realCellReadGeometry data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0).actualRowValue
            a B (realDecodedRowCoefficient data s W) x r ∈ targets
              (realCellOutsideCounts data s ha hμ (realActiveVarianceCenterNonneg data Y)
                hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x) r) ∧
          realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} /
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} ≤
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realHeightProtocolRowPivots data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 k τ η r)

/-- Paper: X:atom, literally the conditional
probability for every real target base B>1 and real source Y at every positive-mass original eta fiber, uniformly for
all target families depending on the actual outer counts. All constants
and the real source agree with the joint-mass formulation.
-/
theorem realBaseActiveOuterTargetConditionalAtoms {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |realTargetLogRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealBaseActiveOuterTargetConditionalAtomsAt data hB κ Cpad CT gap C Y := by
  obtain ⟨C, hC, hmain⟩ := realBaseActiveOuterTargetAtoms data hB hk hc₀ htype hCpad
  refine ⟨C, hC, ?_⟩
  intro CT gap hCT hgap
  filter_upwards [hmain CT gap hCT hgap] with Y hY
  obtain ⟨hμ, hbμ, hH, hθ0, hθ1, hatom⟩ := hY
  refine ⟨hμ, hbμ, hH, hθ0, hθ1, ?_⟩
  intro s W targets htargets η hη
  exact (div_le_iff₀ hη).mpr (by
    simpa only [mul_comm] using hatom s W targets htargets η)

#print axioms realBaseActiveOuterTargetConditionalAtoms
end
end LambertDigits.Foundations.Analytic

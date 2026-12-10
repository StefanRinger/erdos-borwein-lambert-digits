import LambertDigits.Foundations.Analytic.RealActiveOuterTargetAtoms
import LambertDigits.Foundations.Analytic.RealBaseCellTargetAtoms
import LambertDigits.Foundations.Analytic.RealBaseAtomWidth

/-! complete real-scale atoms for arbitrary separated
interval targets and arbitrary actual outer-count target families. -/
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
def RealBaseActiveOuterTargetAtomsAt {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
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
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | (∀ r, (realCellReadGeometry data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0).actualRowValue
            a B (realDecodedRowCoefficient data s W) x r ∈ targets
              (realCellOutsideCounts data s ha hμ (realActiveVarianceCenterNonneg data Y)
                hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x) r) ∧
          realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realHeightProtocolRowPivots data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 k τ η r)

/-- Paper: X:atom. The complete real-base and real-scale target-set
atom bound, for the original shared product-Poisson field, actual eta and
actual selected pivots. The constant precedes target width and gap; only
the threshold depends on them. The target base B is any real number greater than one with the stated finite-type angle. The target may depend on the complete actual outside-count vector, which is frozen only inside each raw fiber.
-/
theorem realBaseActiveOuterTargetAtoms {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |realTargetLogRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealBaseActiveOuterTargetAtomsAt data hB κ Cpad CT gap C Y := by
  let angle := realTargetLogRatio a B
  have ha : 0 < angle := realTargetLogRatioPos data hB
  have haBase : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := data.two_le_a; omega)
  have hlog : Real.log a * angle = Real.log B := by
    dsimp only [angle, realTargetLogRatio]
    field_simp [(Real.log_pos haBase).ne']
  let cstar := paperReserveConstant angle
  have hcstar : 0 < cstar := paperReserveConstant_pos ha
  let C := paperAtomConstant angle κ cstar
  have hC : 0 < C := paperAtomConstant_pos ha hcstar
  have hcabs : 0 < |(data.coeff 1 : ℝ)| := abs_pos.mpr (exceptional_constant_ne_zero data)
  have hκ : 0 < κ := by linarith
  have hCK : 0 < 1 / angle + 1 := by positivity
  refine ⟨C, hC, ?_⟩
  intro CT gap hCT hgap
  let CT0 := CT / |(data.coeff 1 : ℝ)|
  let gap0 := gap / |(data.coeff 1 : ℝ)|
  have hCT0 : 0 ≤ CT0 := div_nonneg hCT hcabs.le
  have hgap0 : 0 < gap0 := div_pos hgap hcabs
  filter_upwards [realBaseActiveWidthEventually data hκ hCT0 hCK (by linarith : 0 < B) hlog hCpad,
    realBaseActiveGapEventually data hκ hgap0 hCpad,
    data.activeWindowMass_tendsto.eventually_ge_atTop 36,
    realActiveVarianceCenterLtWindowMass data,
    (RealCoverage.cellHeightTendsto data.activeScale data.activeWindowMass data.activeScale_tendsto
      (RealCoverage.activeMeanBounds data)).eventually_gt_atTop 0,
    RealCoverage.cellWindowLengthLargeEventually data.activeScale data.activeWindowMass ha
      data.activeScale_tendsto (RealCoverage.activeMeanBounds data)
      (mantissaThreshold haBase hk hc₀ htype + 1),
    RealCoverage.realActiveAtomThetaBetweenZeroOne data hκ hC]
      with Y hwidth hgapY hμ hbμ hH hlarge hθ
  have hμ0 : 0 ≤ data.activeWindowMass Y := by linarith
  refine ⟨hμ0, hbμ, hH, hθ.1, hθ.2, ?_⟩
  intro s W targets htargets η
  apply realRawEventAtomsToHeights data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
    hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y)
    (atomGap (a : ℝ) κ (poissonCellHeight (data.activeWindowMass Y))
      (RealCoverage.tolerance data.activeScale Y))
    (RealCoverage.reserveThreshold data.activeScale data.activeWindowMass angle Y)
    (fun x => ∀ r, (realCellReadGeometry data s ha hμ0
      (realActiveVarianceCenterNonneg data Y) hbμ hH
      (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
      (RealCoverage.tolerance data.activeScale Y)).actualRowValue a B
        (realDecodedRowCoefficient data s W) x r ∈ targets
        (realCellOutsideCounts data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
          (RealCoverage.tolerance data.activeScale Y) x) r)
    (C * cellWidth κ (poissonCellHeight (data.activeWindowMass Y)) /
      roughDensity (data.activeDilation Y)) _ η
  intro x₀
  let G := realCellReadGeometry data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
    hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y)
  let raw := realRawCellProtocol data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
    hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y)
  let outside := realCellOutsideCounts data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
    hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y)
  have hfrozen := rawFiberEventMassCongr
    (poissonProductWeight (fun _ : ↥(realCellReadWindow (data.activeDilation Y)
      (RealCoverage.readLength data.activeScale Cpad Y)) => data.activeWindowMass Y)) raw x₀
    (fun x => ∀ r, G.actualRowValue a B (realDecodedRowCoefficient data s W) x r ∈ targets (outside x) r)
    (fun x => ∀ r, G.actualRowValue a B (realDecodedRowCoefficient data s W) x r ∈ targets (outside x₀) r)
    (by
      intro x hx
      have ho := realCellOutsideCountsOfRawEqual data s ha hμ0
        (realActiveVarianceCenterNonneg data Y) hbμ hH
        (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
        (RealCoverage.tolerance data.activeScale Y) hx
      change outside x = outside x₀ at ho
      rw [ho])
  rw [hfrozen]
  have hiota : (CT / (B : ℝ) ^ data.activeWordLength Y) / |(data.coeff 1 : ℝ)| =
      CT0 / (B : ℝ) ^ data.activeWordLength Y := by dsimp only [CT0]; ring
  have hh := realBaseCellRawTargetAtom data s ha hμ (realActiveVarianceCenterNonneg data Y)
    hbμ hH rfl (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y) hk hc₀ hcstar
    (by simpa only [RealCoverage.activeRoughnessEq] using RealCoverage.roughnessPos data.activeScale Y)
    (by linarith : 0 < B) haBase hlog htype
    (CT / (B : ℝ) ^ data.activeWordLength Y) gap
    (fun c hc => hlarge (realActiveVarianceCenter data Y) c)
    (fun K hK hKH q hq => hwidth K hK hKH q _ (le_of_eq hiota) hq)
    (fun q _hlo hhi => hgapY q hhi)
    x₀ (targets (outside x₀)) (htargets (outside x₀))
  simpa only [realActiveWordAtomReserveEq, RealCoverage.cellHeight, C, cstar,
    Set.mem_setOf_eq] using hh

#print axioms realBaseActiveOuterTargetAtoms
end
end LambertDigits.Foundations.Analytic

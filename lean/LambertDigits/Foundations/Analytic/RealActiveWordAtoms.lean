import LambertDigits.Foundations.Analytic.RealCellRawAtoms
import LambertDigits.Foundations.Analytic.RealCellProtocolAtoms
import LambertDigits.Foundations.Analytic.RealActiveAtomWidth
import LambertDigits.Foundations.Analytic.RealActiveInformationGain
import LambertDigits.Foundations.Analytic.RealCellCenters
import LambertDigits.Foundations.Analytic.RealActiveReadWindow

/-! Real-Y word atoms on the exact shared Ecap/eta protocol.
This closes the word-cylinder scope of F.14. The paper's arbitrary
separated target sets remain a distinct, explicitly recorded open scope. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the genuine real-scale WORD-fiber
conclusion, with original Ecap field, height protocol eta, actual P_d,
and the literal factor C*delta/rho. This predicate does not claim the
broader arbitrary target-set scope.
-/
def RealActiveWordAtomsAt {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    (κ Cpad C Y : ℝ) : Prop :=
  let angle := logRatio a B
  let ha := logRatio_pos data.two_le_a hB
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
      ∀ word : ↥(Ioc (D / 2) D) → Fin (B ^ L),
      ∀ η : RealCellIndex D L H angle μ → Multiset ℤ,
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | (realCellReadGeometry data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0).actualRowCode
            (by omega : 0 < B) L a (realDecodedRowCoefficient data s W) x = word ∧
          realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥T => μ))
        {x | realCellHeightProtocol data s ha hμ (realActiveVarianceCenterNonneg data Y)
          hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 x = η} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realHeightProtocolRowPivots data s ha hμ (realActiveVarianceCenterNonneg data Y)
            hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W L0 k τ η r)

/-- Paper: X:atom, the literal reserve in the atom
construction equals the reserve already used by the real coverage theorem.
-/
theorem realActiveWordAtomReserveEq {a : ℕ} (data : MStarDataDiv a) (angle Y : ℝ) :
    RealCoverage.reserveThreshold data.activeScale data.activeWindowMass angle Y =
      paperReserveConstant angle * roughDensity (data.activeDilation Y) *
        poissonCellHeight (data.activeWindowMass Y) := by
  rw [RealCoverage.reserveThreshold, RealCoverage.activeRoughnessEq]
  rfl

/-- Paper: X:atom, unconditional real-scale word-fiber
atoms on exactly the real coverage protocol. The only hypothesis besides
data is the stated logarithmic finite-type estimate. All numeric width,
gap and source parameters are discharged; the constant is independent of
Y, the residue s, the remainder W and the height protocol eta.
-/
theorem realActiveWordAtoms {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, RealActiveWordAtomsAt data hB κ Cpad C Y := by
  let angle := logRatio a B
  have ha : 0 < angle := logRatio_pos data.two_le_a hB
  have haBase : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := data.two_le_a; omega)
  have hlog : Real.log a * angle = Real.log B := by
    dsimp only [angle, logRatio]
    field_simp [(Real.log_pos haBase).ne']
  let cstar := paperReserveConstant angle
  have hcstar : 0 < cstar := paperReserveConstant_pos ha
  let C := paperAtomConstant angle κ cstar
  have hC : 0 < C := paperAtomConstant_pos ha hcstar
  let CT : ℝ := 1 / |(data.coeff 1 : ℝ)|
  have hCT : 0 < CT := one_div_pos.mpr (abs_pos.mpr (exceptional_constant_ne_zero data))
  have hκ : 0 < κ := by linarith
  have hCK : 0 < 1 / angle + 1 := by positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [realActiveAtomWidthEventually data hκ hCT.le hCK hB hCpad,
    realActiveAtomGapEventually data hκ hCT.le hCT hB hCpad,
    data.activeWindowMass_tendsto.eventually_ge_atTop 36,
    realActiveVarianceCenterLtWindowMass data,
    (RealCoverage.cellHeightTendsto data.activeScale data.activeWindowMass data.activeScale_tendsto
      (RealCoverage.activeMeanBounds data)).eventually_gt_atTop 0,
    RealCoverage.cellWindowLengthLargeEventually data.activeScale data.activeWindowMass ha
      data.activeScale_tendsto (RealCoverage.activeMeanBounds data)
      (mantissaThreshold haBase hk hc₀ htype + 1),
    RealCoverage.realActiveAtomThetaBetweenZeroOne data hκ hC]
      with Y hwidth hgap hμ hbμ hH hlarge hθ
  have hμ0 : 0 ≤ data.activeWindowMass Y := by linarith
  refine ⟨hμ0,hbμ,hH,hθ.1,hθ.2,?_⟩
  intro s W word η
  apply realRawWordAtomsToHeights data s ha hμ0 (realActiveVarianceCenterNonneg data Y)
    hbμ hH (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y)
    (atomGap (a : ℝ) κ (poissonCellHeight (data.activeWindowMass Y))
      (RealCoverage.tolerance data.activeScale Y))
    (RealCoverage.reserveThreshold data.activeScale data.activeWindowMass angle Y)
    (by omega : 0 < B) (C * cellWidth κ (poissonCellHeight (data.activeWindowMass Y)) /
      roughDensity (data.activeDilation Y)) word _ η
  intro x₀
  have hiota : (1 / (B : ℝ) ^ data.activeWordLength Y) / |(data.coeff 1 : ℝ)| =
      CT / (B : ℝ) ^ data.activeWordLength Y := by dsimp only [CT]; ring
  have hh := realCellRawWordAtom data s ha hμ (realActiveVarianceCenterNonneg data Y)
    hbμ hH rfl (RealCoverage.wordLengthLeReadLength data.activeScale Cpad Y) W
    (RealCoverage.tolerance data.activeScale Y) hk hc₀ hcstar
    (by simpa only [RealCoverage.activeRoughnessEq] using RealCoverage.roughnessPos data.activeScale Y) (by omega : 0 < B) haBase hlog htype
    (fun c hc => hlarge (realActiveVarianceCenter data Y) c)
    (fun K hK hKH q hq => hwidth K hK hKH q _ (le_of_eq hiota) hq)
    (fun q hlo hhi => hgap q _ (le_of_eq hiota) hlo hhi) x₀ word
  simpa only [realActiveWordAtomReserveEq, RealCoverage.cellHeight, C, cstar] using hh

end
end LambertDigits.Foundations.Analytic

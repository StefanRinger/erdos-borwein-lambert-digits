import LambertDigits.Foundations.Analytic.ComplexBlockSpectrum
import LambertDigits.Foundations.Analytic.ComplexMatrixSpectralTail
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.CoordinateProjection

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical NNReal ENNReal
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:norm, the existing noncommuting resolvent transfer applies to the actual complex block spectral parameter and any coordinate projection.
-/
theorem complexMatrixCompressionOfRadius (A : D → Matrix V V ℂ)
    (keep : V → Prop) (R : ℝ) (hR : 0 ≤ R)
    (hself : ∀ d i j, A d i j = star (A d j i))
    (hsingle : ∀ d, ‖matrixOperator (A d)‖ ≤ R)
    (hsquare : ∀ v : EuclideanSpace ℂ V, coordinateProjection keep v = v →
      (∑ d, ‖matrixOperator (A d) v‖ ^ 2) ≤ R ^ 2 * ‖v‖ ^ 2)
    (hradius : complexMatrixSpectralRadius (blockPhaseMatrix A) ≤ R) :
    ‖coordinateProjection keep * (∑ d, matrixOperator (A d)) *
      coordinateProjection keep‖ ≤ 3 * R := by
  apply noncommuting_spectral_transfer (fun d => matrixOperator (A d))
    (fun d => matrixOperator_selfAdjoint _ (hself d))
    (coordinateProjection keep) (coordinateProjection_selfAdjoint keep)
    (coordinateProjection_idempotent keep) ⟨R,hR⟩
  · exact hsingle
  · intro v hv
    exact hsquare v hv
  · rw [complexBlockSpectralRadius]
    have ht : spectralRadius ℂ (matrixOperator (blockPhaseMatrix A)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm (𝕜 := ℂ) _)
    rw [← ENNReal.ofReal_toReal ht]
    convert ENNReal.ofReal_le_ofReal hradius using 1
    · rfl
    · exact (ENNReal.ofReal_eq_coe_nnreal hR).symm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.complexMatrixCompressionOfRadius

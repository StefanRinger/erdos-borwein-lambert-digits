import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.BlockOperatorSpectrum
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPhysicalMatrix

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]

/-- Paper: as:norm, the actual complex nonbacktracking block operator is conjugate to the same block matrix, with no change of phases.
-/
theorem complexBlockOperatorConjugacy (A : D → Matrix V V ℂ) :
    (blockEuclideanEquiv (D := D) (V := V)).conjContinuousAlgEquiv
      (nonbacktrackingContinuous (fun d => matrixOperator (A d))) =
      matrixOperator (blockPhaseMatrix A) := by
  ext v x
  rcases x with ⟨d,i⟩
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, blockEuclideanEquiv_apply]
  change (∑ l ∈ univ.erase d, matrixOperator (A l)
    (blockEuclideanEquiv.symm v l)) i = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, matrixOperator_apply,
    blockEuclideanEquiv_symm_apply]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ l : D, if d ≠ l then ∑ j : V, A l i j * v (l,j) else 0 := by
      have he : univ.erase d = univ.filter (fun l : D => d ≠ l) := by
        ext l
        simp [ne_comm]
      rw [he,sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      by_cases hd : d ≠ l <;> simp [blockPhaseMatrix,hd]

/-- Paper: as:norm, the exact spectral parameter is unchanged by the complex block conjugacy.
-/
theorem complexBlockSpectralRadius (A : D → Matrix V V ℂ) :
    spectralRadius ℂ (nonbacktrackingContinuous (fun d => matrixOperator (A d))) =
      spectralRadius ℂ (matrixOperator (blockPhaseMatrix A)) := by
  let e := (blockEuclideanEquiv (D := D) (V := V)).conjContinuousAlgEquiv
  have hs := AlgEquiv.spectrum_eq e (nonbacktrackingContinuous (fun d => matrixOperator (A d)))
  rw [complexBlockOperatorConjugacy] at hs
  simp only [spectralRadius_eq_of_unital,hs]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.complexBlockOperatorConjugacy
#print axioms LambertDigits.Foundations.Analytic.complexBlockSpectralRadius

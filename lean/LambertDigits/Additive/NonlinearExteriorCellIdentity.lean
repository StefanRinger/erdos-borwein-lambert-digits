import LambertDigits.Additive.NonlinearSourceWindowDefinitions
import LambertDigits.Additive.NonlinearExteriorSources
import LambertDigits.Additive.NonlinearOutputSources

/-! # Exact original normalization of nonlinear exterior cells -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Poisson.Hits LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original finite class mixture is the unchanged arithmetic sample mean. -/
theorem originalClassMixtureEq (N : ℝ) (Q : ℕ) (f : ℕ→ℝ) :
    (∑a : Fin Q,(Q : ℝ)⁻¹*classesMean N Q a.val f)=samplesMean N Q f := by
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a f)]
  simp only [samplesMean,one_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the true normalized exterior-cell count is exactly the original word
average of the literal exterior-cell tests, at every source point. -/
theorem exteriorCellsRatioEq (alpha η Y : ℝ) (n : ℕ) :
    ((nonlinearExteriorCells (powerOmegaShift alpha) (words η Y)
      (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n).card : ℝ)/
      cellCount alpha η Y=
      (∑d∈words η Y,TameModel.outsideCellTest (powerOmegaShift alpha) (coverIndex d n)
        (readLength alpha Y) (margin alpha Y) (wordLength alpha Y))/(words η Y).card := by
  rw [nonlinearExteriorCellsCard]
  unfold TameModel.outsideCellTest cellCount
  simp only [←sum_div,div_div,Nat.cast_mul,mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
averaging true exterior cells under the unchanged initial classes gives
exactly the already bounded original AP exterior mean. -/
theorem exteriorCellsMeanEq (alpha η Y : ℝ) :
    (∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*
      classesMean (PaperParameter.N Y) (PaperParameter.Q Y) a.val (fun n =>
        ((nonlinearExteriorCells (powerOmegaShift alpha) (words η Y)
          (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n).card : ℝ)))/
      cellCount alpha η Y=exteriorCellMean alpha η Y := by
  rw [originalClassMixtureEq]
  calc
    _ = samplesMean (PaperParameter.N Y) (PaperParameter.Q Y) (fun n =>
        ((nonlinearExteriorCells (powerOmegaShift alpha) (words η Y)
          (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n).card : ℝ)/
          cellCount alpha η Y) := by
      simp_rw [←sum_point_mass_mul (PaperParameter.Q_pos Y)]
      rw [sum_div]
      apply sum_congr rfl
      intro n hn
      ring
    _ = _ := by
      simp_rw [exteriorCellsRatioEq]
      exact nonlinearSampleWordAverage (words η Y) (PaperParameter.N Y) (PaperParameter.Q_pos Y) _

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.exteriorCellsMeanEq

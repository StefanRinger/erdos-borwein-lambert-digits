import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.BlockTesting
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedComplexEdges

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the projected padding vector is the actual scalar with both original cuts.
-/
theorem projectedPaddingScalar {V:Type*} [Fintype V] [DecidableEq V]
    (Q:Finset ℕ) (L:ℝ) (site:V→ℤ) (keep:ℤ→Prop) (F:ℤ→ℂ) (i:V) :
    coordinateProjection (fun i=>keep (site i)) (paddingTestVector Q L site F) i =
      retainedComplexScalar (actualPaddingVertex Q)
        (fun n=>keep n ∧ actualPaddingDegreeCut Q L n) F (site i) := by
  by_cases hk:keep (site i) <;> by_cases hc:actualPaddingDegreeCut Q L (site i) <;>
    simp [coordinateProjection_apply,paddingTestVector,retainedComplexScalar,hk,hc]

/-- Paper: as:directed, exact two-vector expansion of EAE on the unchanged padding tests.
-/
theorem projectedPaddingBilinearExpansion {V:Type*} [Fintype V] [DecidableEq V]
    (Q:Finset ℕ) (L:ℝ) (site:V→ℤ) (keep:ℤ→Prop) (A:Matrix V V ℂ)
    (F G:ℤ→ℂ) :
    inner ℂ (paddingTestVector Q L site (fun n=>star (F n)))
      ((coordinateProjection (fun i=>keep (site i))*matrixOperator A*
        coordinateProjection (fun i=>keep (site i))) (paddingTestVector Q L site G)) =
      ∑ i,∑ j, star (retainedComplexScalar (actualPaddingVertex Q)
        (fun n=>keep n ∧ actualPaddingDegreeCut Q L n) (fun n=>star (F n)) (site i)) *
        A i j * retainedComplexScalar (actualPaddingVertex Q)
        (fun n=>keep n ∧ actualPaddingDegreeCut Q L n) G (site j) := by
  let proj:=coordinateProjection (fun i=>keep (site i))
  let vf:=paddingTestVector Q L site (fun n=>star (F n))
  let vg:=paddingTestVector Q L site G
  have he := (coordinateProjection_selfAdjoint (fun i=>keep (site i))).isSymmetric vf
    (matrixOperator A (proj vg))
  change inner ℂ (proj vf) _ = inner ℂ vf (proj _) at he
  change inner ℂ vf (proj (matrixOperator A (proj vg))) = _
  rw [← he]
  change (∑i,(∑j,A i j * (proj vg) j)*star ((proj vf) i)) = _
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [proj,vf,vg]
  rw [projectedPaddingScalar,projectedPaddingScalar]
  ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.projectedPaddingScalar
#print axioms LambertDigits.Foundations.Analytic.projectedPaddingBilinearExpansion

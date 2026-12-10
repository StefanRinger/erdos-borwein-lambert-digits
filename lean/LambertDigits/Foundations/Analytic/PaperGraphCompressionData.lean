import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphLiteral
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.CoordinateProjection

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:norm, the literal projection onto the retained selected-prime degree.
-/
def paperGraphDegreeKeep (W L : ℝ) (arithmeticOrigin : ℤ)
    (i : Fin ⌈Real.exp (103*L)⌉₊) : Prop :=
  (actualPaddingDegree (univ.biUnion
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)))
      ((i.val:ℤ)+arithmeticOrigin) : ℝ) ≤ 6*W*primeSupplyCount W L

/-- Paper: as:norm, the actual projected sum of U_d+U_d*, with the original numerical phases and both source origins.
-/
def paperGraphCompression (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) :
    EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊) →L[ℂ]
      EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊) :=
  let proj := coordinateProjection (paperGraphDegreeKeep W L arithmeticOrigin)
  proj * (∑ d : graphTuples W L,
    matrixOperator (graphForwardMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d +
      (graphForwardMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d).conjTranspose)) * proj

/-- Paper: as:norm, the retained degree projection has exactly the printed support condition.
-/
theorem paperGraphDegreeSupport (W L : ℝ) (origin : ℤ)
    (v : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊))
    (hv : coordinateProjection (paperGraphDegreeKeep W L origin) v = v)
    (i : Fin ⌈Real.exp (103*L)⌉₊) (hi : v i ≠ 0) :
    (actualPaddingDegree (univ.biUnion
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)))
      ((i.val:ℤ)+origin) : ℝ) ≤ 6*W*primeSupplyCount W L :=
  coordinateProjection_support _ v hv i hi

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperGraphDegreeSupport

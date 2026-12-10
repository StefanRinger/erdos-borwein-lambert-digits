import LambertDigits.Foundations.Analytic.PaperGraphRows
import LambertDigits.Foundations.Analytic.PaperGraphCompressionData
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualCenterDegree

/-! the literal 4K²(8W)^J square-function bound for the actual complex Paper matrices.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ)

/-- Paper: as:norm, summing the actual complex matrix
squares needs the selected-prime degree bound only on the support of v.
-/
theorem paperHermitianSquareSumSupport (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (v : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊))
    (hdegree : ∀ i, v i ≠ 0 →
      (actualPaddingDegree (univ.biUnion
        (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)))
        ((i.val:ℤ)+arithmeticOrigin) : ℝ) ≤ 6*W*primeSupplyCount W L) :
    (∑ d : graphTuples W L,
      ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d) v‖ ^ 2) ≤
      4 * (Real.exp (4*primeSupplyCount W L)) ^ 2 *
        (8*W) ^ primeSupplyCount W L * ‖v‖ ^ 2 := by
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)
  let K := Real.exp (4*primeSupplyCount W L)
  have hcenter (i : Fin ⌈Real.exp (103*L)⌉₊) (hi : v i ≠ 0) :
      (∑ d : graphTuples W L, |centeredTuple (graphTupleProduct W L d).primeFactors
        ((i.val:ℤ)+arithmeticOrigin)| ^ 2) ≤ (8*W) ^ primeSupplyCount W L := by
    exact actual_centeredTuple_square_sum_le P (paperCenteredPrimeBands_prime _ _ _)
      (paperCenteredPrimeBands_disjoint _ _ _
        (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW))
      ((i.val:ℤ)+arithmeticOrigin) W hV (hdegree i hi)
  calc
    _ ≤ ∑ d : graphTuples W L, 4*K^2 *
        ∑ i, |centeredTuple (graphTupleProduct W L d).primeFactors
          ((i.val:ℤ)+arithmeticOrigin)| ^ 2 * ‖v i‖ ^ 2 := by
      apply sum_le_sum
      intro d _
      exact paperHermitianLocalizedSquare h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin hξ d v
    _ = 4*K^2 * ∑ i,
        (∑ d : graphTuples W L, |centeredTuple (graphTupleProduct W L d).primeFactors
          ((i.val:ℤ)+arithmeticOrigin)| ^ 2) * ‖v i‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ 4*K^2 * ∑ i, ((8*W) ^ primeSupplyCount W L) * ‖v i‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_right (hcenter i hi) (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, EuclideanSpace.norm_sq_eq]
      dsimp only [K]
      ring

/-- Paper: as:norm, the exact displayed square-function
bound for v=Ev with the Paper's actual selected-prime projection E.
-/
theorem paperHermitianSquareSum (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (v : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊))
    (hv : coordinateProjection (paperGraphDegreeKeep W L arithmeticOrigin) v = v) :
    (∑ d : graphTuples W L,
      ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d) v‖ ^ 2) ≤
      4 * (Real.exp (4*primeSupplyCount W L)) ^ 2 *
        (8*W) ^ primeSupplyCount W L * ‖v‖ ^ 2 := by
  exact paperHermitianSquareSumSupport h l b W L η j hh hL hW hshift ξ
    arithmeticOrigin progressionOrigin hξ hV v
    (paperGraphDegreeSupport W L arithmeticOrigin v hv)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperHermitianSquareSumSupport
#print axioms LambertDigits.Foundations.Analytic.paperHermitianSquareSum

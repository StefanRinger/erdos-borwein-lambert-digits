import LambertDigits.Foundations.Analytic.BilinearWeightedMatrix
import LambertDigits.Foundations.Analytic.PaperGraphRows
import LambertDigits.Foundations.Analytic.PaperGraphCompressionData
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ProjectedGraphTesting

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the original numerical tuple
centers satisfy the AGM bound on the actual selected-prime degree cut.
-/
theorem paperTupleAbsoluteCenterSum (W L : ℝ) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (n : ℤ)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (hdegree : (actualPaddingDegree (univ.biUnion
      (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))) n : ℝ)
        ≤ 6*W*primeSupplyCount W L) :
    (∑ d : graphTuples W L,
      |centeredTuple (graphTupleProduct W L d).primeFactors n|) ≤
      (8*W)^primeSupplyCount W L := by
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)
  have hprime := paperCenteredPrimeBands_prime (L^(199/200:ℝ)) W
    (primeSupplyCount W L)
  have hdisjoint := paperCenteredPrimeBands_disjoint (L^(199/200:ℝ)) W
    (primeSupplyCount W L) (Real.rpow_nonneg hL _) hW
  have hb := sum_familyCenter_abs_le P hprime hdisjoint n W hV hdegree
  have he (d : graphTuples W L) :
      familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d n =
        centeredTuple (graphTupleProduct W L d).primeFactors n :=
    familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property) d
      (selectedPrimeValues_injective _ hdisjoint) n
  simpa only [he] using hb

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (arithmeticOrigin progressionOrigin : ℤ)

/-- Paper: as:directed, the deterministic bad-block
estimate for the actual complex Hermitian matrices and two independent tests.
-/
theorem paperHermitianBilinearSupport (hξ : ∀ d q, ‖ξ d q‖≤1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (v w : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊))
    (hv : ∀ i, ‖v i‖≤actualPaddingVertex (truncatedPaddingSupply L)
      ((i.val:ℤ)+arithmeticOrigin))
    (hw : ∀ i, ‖w i‖≤actualPaddingVertex (truncatedPaddingSupply L)
      ((i.val:ℤ)+arithmeticOrigin))
    (hdegree : ∀ i, v i≠0 → paperGraphDegreeKeep W L arithmeticOrigin i)
    (hcut : ∀ i, v i≠0 → actualPaddingDegreeCut (truncatedPaddingSupply L) L
      ((i.val:ℤ)+arithmeticOrigin)) :
    ‖inner ℂ v ((∑ d : graphTuples W L,
      matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d)) w)‖ ≤
      (⌈Real.exp (103*L)⌉₊:ℝ) * (2*Real.exp (4*primeSupplyCount W L)*
        (8*W)^primeSupplyCount W L) * (5:ℝ)^(400*Real.log L) := by
  let B := paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
    arithmeticOrigin progressionOrigin
  let g := fun i : Fin ⌈Real.exp (103*L)⌉₊ =>
    actualPaddingVertex (truncatedPaddingSupply L) ((i.val:ℤ)+arithmeticOrigin)
  have hg (i) : 0<g i := actualPaddingVertex_pos _ _
  have hrow (i) (hi : v i≠0) :
      (∑ k, ‖∑ d : graphTuples W L, B d i k‖*g k/g i) ≤
        2*Real.exp (4*primeSupplyCount W L)*(8*W)^primeSupplyCount W L := by
    calc
      _ ≤ ∑ k, (∑ d : graphTuples W L, ‖B d i k‖)*g k/g i := by
        apply sum_le_sum
        intro k _
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hg k).le) (hg i).le
      _ = ∑ d : graphTuples W L, ∑ k, ‖B d i k‖*g k/g i := by
        simp only [sum_mul,sum_div]
        rw [sum_comm]
      _ ≤ ∑ d : graphTuples W L, 2*Real.exp (4*primeSupplyCount W L)*
          |centeredTuple (graphTupleProduct W L d).primeFactors
            ((i.val:ℤ)+arithmeticOrigin)| := by
        apply sum_le_sum
        intro d _
        exact paperHermitianWeightedRow h l b W L η j hh hL hW hshift ξ
          arithmeticOrigin progressionOrigin hξ d i
      _ = 2*Real.exp (4*primeSupplyCount W L) *
          ∑ d : graphTuples W L,
            |centeredTuple (graphTupleProduct W L d).primeFactors
              ((i.val:ℤ)+arithmeticOrigin)| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (paperTupleAbsoluteCenterSum W L (zero_le_one.trans hL) (zero_le_one.trans hW)
          _ hV (hdegree i hi)) (by positivity)
  have hb := weightedMatrixBilinearUniform (fun i k => ∑d : graphTuples W L,B d i k)
    g (2*Real.exp (4*primeSupplyCount W L)*(8*W)^primeSupplyCount W L)
    ((5:ℝ)^(400*Real.log L)) hg (by positivity) (by positivity)
    v w hv hw hrow
    (fun i hi => paddingVertex_cut_bound _ L _ (hcut i hi))
  rw [matrixOperator_sum] at hb
  simpa only [Fintype.card_fin] using hb

/-- Paper: as:directed, both actual padding tests obey
the printed deterministic bound on every block, including exceptional blocks.
-/
theorem paperCompressionBilinearBound (hξ : ∀ d q, ‖ξ d q‖≤1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (f g : ℤ→ℂ) (hf : ∀n,‖f n‖≤1) (hg : ∀n,‖g n‖≤1) :
    let site := fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+arithmeticOrigin
    let v := paddingTestVector (truncatedPaddingSupply L) L site f
    let w := paddingTestVector (truncatedPaddingSupply L) L site g
    ‖inner ℂ v (paperGraphCompression h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin w)‖ ≤
      (⌈Real.exp (103*L)⌉₊:ℝ) * (2*Real.exp (4*primeSupplyCount W L)*
        (8*W)^primeSupplyCount W L) * (5:ℝ)^(400*Real.log L) := by
  dsimp only
  let site := fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+arithmeticOrigin
  let keep := paperGraphDegreeKeep W L arithmeticOrigin
  let proj := coordinateProjection keep
  let v := paddingTestVector (truncatedPaddingSupply L) L site f
  let w := paddingTestVector (truncatedPaddingSupply L) L site g
  have hcoord (F : ℤ→ℂ) (hF : ∀ n,‖F n‖≤1) (i) :
      ‖proj (paddingTestVector (truncatedPaddingSupply L) L site F) i‖ ≤
        actualPaddingVertex (truncatedPaddingSupply L) (site i) := by
    rw [coordinateProjection_apply]
    split_ifs
    · exact paddingTestVector_apply_norm_le _ L site F hF i
    · simpa only [norm_zero] using (actualPaddingVertex_pos _ (site i)).le
  have hsupp (i) (hi : proj v i≠0) : keep i ∧
      actualPaddingDegreeCut (truncatedPaddingSupply L) L (site i) :=
    projected_paddingTestVector_support _ L site f keep i hi
  have hb := paperHermitianBilinearSupport h l b W L η j hh hL hW hshift ξ
    arithmeticOrigin progressionOrigin hξ hV (proj v) (proj w)
    (hcoord f hf) (hcoord g hg) (fun i hi => (hsupp i hi).1)
    (fun i hi => (hsupp i hi).2)
  have he := (coordinateProjection_selfAdjoint keep).isSymmetric v
    ((∑d : graphTuples W L,matrixOperator
      (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d)) (proj w))
  change inner ℂ (proj v) _ = inner ℂ v (proj _) at he
  exact (le_of_eq (congrArg norm he.symm)).trans hb

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperTupleAbsoluteCenterSum
#print axioms LambertDigits.Foundations.Analytic.paperHermitianBilinearSupport
#print axioms LambertDigits.Foundations.Analytic.paperCompressionBilinearBound

import LambertDigits.Foundations.Analytic.DirectedPaddingMatrix
import LambertDigits.Foundations.Analytic.PaperDirectedEdgeData
import LambertDigits.Foundations.Analytic.PaperDirectedTesting

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable (h l b:ℕ) (W L η:ℝ) (j:ℤ)
    (hh:0<h) (hL:1≤L) (hW:1≤W) (hshift:(h:ℝ)≤L^(1/100:ℝ))
    (ξ:ℕ→ℕ→ℂ) (F G:ℤ→ℂ) (a:ℤ)

/-- Paper: as:directed, each actual tested forward matrix entry is exactly L times the retained phased numerical edges.
-/
theorem paperDirectedEntryIdentity (d:graphTuples W L)
    (i k:Fin ⌈Real.exp (103*L)⌉₊) :
    star (retainedComplexScalar (actualPaddingVertex (truncatedPaddingSupply L))
      (paperDirectedTestKeep W L) (fun n=>star (F n)) ((i.val:ℤ)+a)) *
      graphForwardMatrix h l b W L η j hh hL hW hshift ξ a a d i k *
      retainedComplexScalar (actualPaddingVertex (truncatedPaddingSupply L))
        (paperDirectedTestKeep W L) G ((k.val:ℤ)+a) =
      ∑q:boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊,
        (L:ℂ)*paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G (d,q)
          ((i.val:ℤ)+a) ((k.val:ℤ)+a) := by
  rw [paperForwardEqIntegerPhase]
  simp only [sub_self,add_zero]
  have ht := integerPhaseEntryTest
    (fun i:Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+a)
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (graphTupleProduct W L) actualPaddingCoefficient
    (fun d q=>(d,q)∈(graphFamily h W L η j hh hL hW hshift).pairs)
    (actualPaddingVertex (truncatedPaddingSupply L)) (fun d=>centeredTuple d.primeFactors)
    L (Real.exp (4*primeSupplyCount W L))
    (paperPaddingExtra (truncatedPaddingSupply L) L (Real.exp (4*primeSupplyCount W L)) η j)
    h (fun n=>¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊
      (fun d q=>(d,q)∈(graphFamily h W L η j hh hL hW hshift).pairs) n)
    (paperDirectedTestKeep W L)
    (fun d=>progressionEdgeGate h l b (graphTupleProduct W L d))
    (fun d q=>ξ (graphTupleProduct W L d) q) F G
    (fun n=>(actualPaddingVertex_pos _ n).ne') d i k
  apply ht.trans
  apply sum_congr rfl
  intro q _
  unfold paperDirectedEdge
  dsimp only
  have hLc : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le hL))
  field_simp

/-- Paper: as:directed, the actual projected matrix block is exactly L times the original retained complex edge sum.
-/
theorem paperDirectedPaddingIdentity :
    paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ F G a =
      (L:ℂ)*∑e:paperDirectedEdges W L,
        ∑i:Fin ⌈Real.exp (103*L)⌉₊,∑k:Fin ⌈Real.exp (103*L)⌉₊,
          paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e
            ((i.val:ℤ)+a) ((k.val:ℤ)+a) := by
  let site:=fun i:Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+a
  let keep:=fun n:ℤ => (actualPaddingDegree (univ.biUnion
    (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))) n:ℝ)
      ≤6*W*primeSupplyCount W L
  let A:=fun d:graphTuples W L => graphForwardMatrix h l b W L η j hh hL hW hshift ξ a a d
  have he := projectedPaddingBilinearExpansion (truncatedPaddingSupply L) L site keep
    (fun i k=>∑d:graphTuples W L,A d i k) F G
  rw [matrixOperator_sum] at he
  change paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ F G a = _ at he
  rw [he]
  simp only [Matrix.sum_apply,mul_sum,sum_mul]
  change (∑i,∑k,∑d:graphTuples W L,
    star (retainedComplexScalar (actualPaddingVertex (truncatedPaddingSupply L))
      (paperDirectedTestKeep W L) (fun n=>star (F n)) ((i.val:ℤ)+a)) *
      graphForwardMatrix h l b W L η j hh hL hW hshift ξ a a d i k *
      retainedComplexScalar (actualPaddingVertex (truncatedPaddingSupply L))
        (paperDirectedTestKeep W L) G ((k.val:ℤ)+a)) = _
  simp_rw [paperDirectedEntryIdentity]
  exact finitePhaseEdgeReorder
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (fun e (i k:Fin ⌈Real.exp (103*L)⌉₊) =>
      (L:ℂ)*paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e
        ((i.val:ℤ)+a) ((k.val:ℤ)+a))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEntryIdentity
#print axioms LambertDigits.Foundations.Analytic.paperDirectedPaddingIdentity

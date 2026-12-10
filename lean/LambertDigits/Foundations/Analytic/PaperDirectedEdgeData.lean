import LambertDigits.Foundations.Analytic.DirectedPaddingEdge
import LambertDigits.Foundations.Analytic.PaperGraphRowMatrix

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:directed, numerical tuple and retained-padding indices.
-/
abbrev paperDirectedEdges (W L:ℝ) :=
  graphTuples W L × boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊

/-- Paper: as:directed, the two actual vertex cuts used by the projection and padding tests.
-/
def paperDirectedTestKeep (W L:ℝ) (n:ℤ) : Prop :=
  (actualPaddingDegree (univ.biUnion
    (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))) n:ℝ)
      ≤6*W*primeSupplyCount W L ∧ actualPaddingDegreeCut (truncatedPaddingSupply L) L n

/-- Paper: as:directed, the original retained complex numerical edge, divided by the matrix scale L.
-/
def paperDirectedEdge (h l b:ℕ) (W L η:ℝ) (j:ℤ)
    (hh:0<h) (hL:1≤L) (hW:1≤W) (hshift:(h:ℝ)≤L^(1/100:ℝ))
    (ξ:ℕ→ℕ→ℂ) (F G:ℤ→ℂ) (e:paperDirectedEdges W L) (n m:ℤ) : ℂ :=
  let data := graphFamily h W L η j hh hL hW hshift
  let d := graphTupleProduct W L e.1
  retainedPhaseEdge
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    actualPaddingCoefficient (fun q => (d,q)∈data.pairs)
    (actualPaddingVertex (truncatedPaddingSupply L)) (centeredTuple d.primeFactors)
    L (Real.exp (4*primeSupplyCount W L))
    (paperPaddingExtra (truncatedPaddingSupply L) L (Real.exp (4*primeSupplyCount W L)) η j d)
    (paperDirectedTestKeep W L)
    (fun z=>¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊ (fun d q=>(d,q)∈data.pairs) z)
    h d e.2.val (progressionEdgeGate h l b d) (ξ d e.2.val) F G n m / (L:ℂ)

/-- Paper: as:directed, inactive tuple-padding pairs have zero displacement.
-/
def paperDirectedStep (h:ℕ) (W L η:ℝ) (j:ℤ)
    (hh:0<h) (hL:1≤L) (hW:1≤W) (hshift:(h:ℝ)≤L^(1/100:ℝ))
    (e:paperDirectedEdges W L) : ℕ :=
  if (graphTupleProduct W L e.1,e.2.val)∈(graphFamily h W L η j hh hL hW hshift).pairs
  then h*e.2.val*graphTupleProduct W L e.1 else 0

end LambertDigits.Foundations.Analytic

import LambertDigits.Foundations.Analytic.ComplexIntegerPhaseEstimates
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphLiteral

/-! the original complex Paper matrix as a translated integer edge matrix.
-/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:norm, translating the arithmetic origin
preserves the literal forward matrix and transports the progression origin.
-/
theorem forwardPhaseMatrixTranslate {D V : Type*}
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (ξ : D → ℕ → ℂ) (a p : ℤ) :
    forwardPhaseMatrix site Q tuple h
      (fun d n m => gate d (n+p) (m+p)) (fun t n => weight t (n+a)) ξ =
    forwardPhaseMatrix (fun i => site i+a) Q tuple h
      (fun d n m => gate d (n+(p-a)) (m+(p-a))) weight ξ := by
  funext d i j
  unfold forwardPhaseMatrix
  apply sum_congr rfl
  intro q _
  have hi : site i+a+(p-a)=site i+p := by ring
  have hj : site j+a+(p-a)=site j+p := by ring
  have he : site j = site i+(SignedStep.mk true (tuple d) q).displacement h ↔
      site j+a = site i+a+(SignedStep.mk true (tuple d) q).displacement h := by omega
  simp only [hi,hj,he]

/-- Paper: as:norm, the exact B_d=U_d+U_d* of the Paper,
including numerical phases, both masks and the two original source coordinates.
-/
def paperHermitianMatrix (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ)
    (d : graphTuples W L) :
    Matrix (Fin ⌈Real.exp (103*L)⌉₊) (Fin ⌈Real.exp (103*L)⌉₊) ℂ :=
  graphForwardMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d +
    (graphForwardMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d).conjTranspose

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ)

/-- Paper: as:norm, exact origin transport of the original
forward matrix, with its graph-family bin and padding cuts unchanged.
-/
theorem paperForwardEqIntegerPhase (d : graphTuples W L) :
    graphForwardMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d =
      let Qp := truncatedPaddingSupply L
      let Q := boundedPaddingDivisors Qp ⌊100*Real.log L⌋₊
      let data := graphFamily h W L η j hh hL hW hshift
      integerPhaseForward (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+arithmeticOrigin)
        Q (graphTupleProduct W L) actualPaddingCoefficient (fun d q => (d,q)∈data.pairs)
        (actualPaddingVertex Qp) (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4*primeSupplyCount W L))
        (paperPaddingExtra Qp L (Real.exp (4*primeSupplyCount W L)) η j) h
        (fun n => ¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊ (fun d q => (d,q)∈data.pairs) n)
        (fun d n m => progressionEdgeGate h l b (graphTupleProduct W L d)
          (n+(progressionOrigin-arithmeticOrigin)) (m+(progressionOrigin-arithmeticOrigin)))
        (fun d q => ξ (graphTupleProduct W L d) q) d := by
  exact congrFun (forwardPhaseMatrixTranslate
    (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ))
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (graphTupleProduct W L) h (fun d => progressionEdgeGate h l b (graphTupleProduct W L d))
    (graphWeight h W L η j hh hL hW hshift)
    (fun d q => ξ (graphTupleProduct W L d) q) arithmeticOrigin progressionOrigin) d

/-- Paper: as:norm, the exact Hermitian matrix is the
same translated actual complex integer matrix, with no numerical surrogate.
-/
theorem paperHermitianEqIntegerPhase (d : graphTuples W L) :
    paperHermitianMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d =
      let Qp := truncatedPaddingSupply L
      let Q := boundedPaddingDivisors Qp ⌊100*Real.log L⌋₊
      let data := graphFamily h W L η j hh hL hW hshift
      integerPhaseHermitian (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)+arithmeticOrigin)
        Q (graphTupleProduct W L) actualPaddingCoefficient (fun d q => (d,q)∈data.pairs)
        (actualPaddingVertex Qp) (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4*primeSupplyCount W L))
        (paperPaddingExtra Qp L (Real.exp (4*primeSupplyCount W L)) η j) h
        (fun n => ¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊ (fun d q => (d,q)∈data.pairs) n)
        (fun d n m => progressionEdgeGate h l b (graphTupleProduct W L d)
          (n+(progressionOrigin-arithmeticOrigin)) (m+(progressionOrigin-arithmeticOrigin)))
        (fun d q => ξ (graphTupleProduct W L d) q) d := by
  unfold paperHermitianMatrix
  rw [paperForwardEqIntegerPhase]
  rfl

/-- Paper: as:norm, every actual Paper B_d is Hermitian.
-/
theorem paperHermitianIsHermitian (d : graphTuples W L) :
    (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d).IsHermitian := by
  exact Matrix.isHermitian_add_transpose_self _

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.forwardPhaseMatrixTranslate
#print axioms LambertDigits.Foundations.Analytic.paperForwardEqIntegerPhase
#print axioms LambertDigits.Foundations.Analytic.paperHermitianEqIntegerPhase
#print axioms LambertDigits.Foundations.Analytic.paperHermitianIsHermitian

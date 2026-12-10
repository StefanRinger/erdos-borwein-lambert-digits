import LambertDigits.Foundations.Analytic.LiteralRetainedCuts
import LambertDigits.Foundations.Analytic.PaperDirectedBinUniform

noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, the common actual numerical
pair predicate in every bin of the deletion and directed estimates.
-/
def paperBinPairActive (h : ℕ) (W L η : ℝ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (j : ℤ) (d q : ℕ) : Prop :=
  (d,q)∈(graphFamily h W L η j hh hL hW hshift).pairs

/-- Paper: as:parametric, the same actual minimal
prohibited witness is deleted by both estimates.
-/
def paperBinWitnessBad (h : ℕ) (W L η : ℝ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (j : ℤ) (n : ℤ) : Prop :=
  ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊
    (paperBinPairActive h W L η hh hL hW hshift j) n

/-- Paper: as:parametric, as:deletion and as:directed (Proposition,
Lemmas), exact equality of each original retained complex
edge in the deletion and directed constructions, including full rho and xi.
-/
theorem paperDirectedEdgeEqFullDeletion (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (hη : 0<η) (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ)
    (e : paperDirectedEdges W L) (n m : ℤ) (hn : 0 < n) (hm : 0 < m) :
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n m =
      ξ (graphTupleProduct W L e.1) e.2.val *
        (liouvilleUntwist F G n m *
          fullDeletionRetainedEdge
            (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
            (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
            (truncatedPaddingSupply L) η (fun d => Real.log d) L
            (Real.exp (4*primeSupplyCount W L)) W
            (paperBinPairActive h W L η hh hL hW hshift)
            h (progressionEdgeGate h l b)
            (paperBinWitnessBad h W L η hh hL hW hshift)
            j (graphTupleProduct W L e.1) e.2.val n m) := by
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)
  let Q := truncatedPaddingSupply L
  let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
  let K := Real.exp (4*primeSupplyCount W L)
  let active := paperBinPairActive h W L η hh hL hW hshift
  let bad := paperBinWitnessBad h W L η hh hL hW hshift
  have he (q : ℕ) (hq : active j (graphTupleProduct W L e.1) q) :
      actualPaddingBin η (Real.log (graphTupleProduct W L e.1)) j q :=
    (mem_primeFamilyPairs.mp hq).2.2.2.2.2.1
  rw [paperDirectedEdgeEqRetained, mul_div_assoc]
  change ξ (graphTupleProduct W L e.1) e.2.val *
      (retainedComplexPrimeEdge P R Q actualPaddingCoefficient (active j)
        L K W (paperPaddingExtra Q L K η j) h (progressionEdgeGate h l b)
        (fun z => ¬bad j z) F G e n m / (L:ℂ)) =
    ξ (graphTupleProduct W L e.1) e.2.val *
      (liouvilleUntwist F G n m * fullDeletionRetainedEdge P R Q η
        (fun d => Real.log d) L K W active h (progressionEdgeGate h l b)
        bad j (graphTupleProduct W L e.1) e.2.val n m)
  rw [retainedComplexPrimeEdge_eq_untwist P R Q actualPaddingCoefficient (active j)
    L K W (paperPaddingExtra Q L K η j) h (progressionEdgeGate h l b)
    (fun z => ¬bad j z) F G e n m hn hm (by linarith)]
  rw [fullDeletionRetainedPaperEdge P R Q
    (fun p hp => truncatedPaddingSupply_prime hp) (filter_subset _ _) η L K W hη
    active h (progressionEdgeGate h l b) bad j (graphTupleProduct W L e.1) e.2.val n m he]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeEqFullDeletion

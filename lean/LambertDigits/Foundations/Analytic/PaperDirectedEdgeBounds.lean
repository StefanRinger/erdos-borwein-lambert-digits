import LambertDigits.Foundations.Analytic.PaperDirectedEdgeData
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedComplexRows

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ)

/-- Paper: as:directed, the numerical phase multiplies
the unchanged retained complex edge; its original scale L is divided exactly once.
-/
theorem paperDirectedEdgeEqRetained (e : paperDirectedEdges W L) (n m : ℤ) :
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n m =
      ξ (graphTupleProduct W L e.1) e.2.val *
        retainedComplexPrimeEdge
          (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))
          (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
          (truncatedPaddingSupply L) actualPaddingCoefficient
          (fun d q => (d,q)∈(graphFamily h W L η j hh hL hW hshift).pairs)
          L (Real.exp (4*primeSupplyCount W L)) W
          (paperPaddingExtra (truncatedPaddingSupply L) L
            (Real.exp (4*primeSupplyCount W L)) η j)
          h (progressionEdgeGate h l b)
          (fun z => ¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊
            (fun d q => (d,q)∈(graphFamily h W L η j hh hL hW hshift).pairs) z)
          F G e n m / (L:ℂ) := by
  unfold paperDirectedEdge retainedPhaseEdge retainedComplexPrimeEdge
  have hk : paperDirectedTestKeep W L = (fun z =>
      (actualPaddingDegree (univ.biUnion
        (paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L))) z:ℝ)
          ≤6*W*primeSupplyCount W L ∧ actualPaddingDegreeCut (truncatedPaddingSupply L) L z) := rfl
  rw [hk]
  simp only [graphTupleProduct]
  split_ifs <;> ring

/-- Paper: as:directed, an ineligible original pair
contributes exactly zero for every pair of sources.
-/
theorem paperDirectedEdgeInactive (e : paperDirectedEdges W L) (n m : ℤ)
    (he : (graphTupleProduct W L e.1,e.2.val)∉
      (graphFamily h W L η j hh hL hW hshift).pairs) :
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n m = 0 := by
  simp [paperDirectedEdge,retainedPhaseEdge,retainedRealEdge,he]

/-- Paper: as:directed, the original edge is supported
at precisely its active numerical displacement, including inactive zero edges.
-/
theorem paperDirectedEdgeSupport (e : paperDirectedEdges W L) (n m : ℤ)
    (hm : m≠n+paperDirectedStep h W L η j hh hL hW hshift e) :
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n m = 0 := by
  by_cases he : (graphTupleProduct W L e.1,e.2.val)∈
      (graphFamily h W L η j hh hL hW hshift).pairs
  · simp only [paperDirectedStep,he,ite_true] at hm
    unfold paperDirectedEdge retainedPhaseEdge
    dsimp only
    rw [retainedRealEdge_support _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm]
    simp
  · exact paperDirectedEdgeInactive h l b W L η j hh hL hW hshift ξ F G e n m he

/-- Paper: as:directed, active-step and full numerical-step
evaluation agree, since every inactive pair vanishes on both sources.
-/
theorem paperDirectedEdgeActiveStep (e : paperDirectedEdges W L) (n : ℤ) :
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
      (n+paperDirectedStep h W L η j hh hL hW hshift e) =
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
      (n+(h*e.2.val*graphTupleProduct W L e.1:ℕ)) := by
  by_cases he : (graphTupleProduct W L e.1,e.2.val)∈
      (graphFamily h W L η j hh hL hW hshift).pairs
  · simp only [paperDirectedStep,he,ite_true]
  · rw [paperDirectedEdgeInactive h l b W L η j hh hL hW hshift ξ F G e n _ he,
      paperDirectedEdgeInactive h l b W L η j hh hL hW hshift ξ F G e n _ he]

/-- Paper: as:directed, the literal bin restriction gives
the printed maximal displacement h exp(100L+1), with the exact natural cutoff.
-/
theorem paperDirectedStepBound (hη : 0<η) (hηone : η≤1)
    (e : paperDirectedEdges W L) :
    paperDirectedStep h W L η j hh hL hW hshift e ≤ h*⌊Real.exp (100*L+1)⌋₊ := by
  unfold paperDirectedStep
  split_ifs with he
  · calc
      _ = h*(graphTupleProduct W L e.1*e.2.val) := by ring
      _ ≤ _ := Nat.mul_le_mul_left h (paddingPairEligible_product_upper hη hηone
        (graphEligible_allowed hη j _ _ (mem_primeFamilyPairs.mp he).2.2.2))
  · exact Nat.zero_le _

/-- Paper: as:directed, the actual one-direction row
majorant D_L, with every numerical phase, gate and retained source unchanged.
-/
theorem paperDirectedEdgeRow (hξ : ∀d q,‖ξ d q‖≤1)
    (hF : ∀n,‖F n‖≤1) (hG : ∀n,‖G n‖≤1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W) (n : ℤ) :
    (∑ e : paperDirectedEdges W L,
      ‖paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
        (n+paperDirectedStep h W L η j hh hL hW hshift e)‖) ≤
      Real.exp (4*primeSupplyCount W L)/L*
        (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L := by
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W (primeSupplyCount W L)
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100*Real.log L⌋₊
  let data := graphFamily h W L η j hh hL hW hshift
  let K := Real.exp (4*primeSupplyCount W L)
  let active := fun d q => (d,q)∈data.pairs
  let extra := paperPaddingExtra Qp L K η j
  let keep := fun z => ¬ProhibitedSite h ⌊L^(1/10:ℝ)⌋₊ active z
  let edge := retainedComplexPrimeEdge P Q Qp actualPaddingCoefficient active
    L K W extra h (progressionEdgeGate h l b) keep F G
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hb := retainedComplexPrimeEdge_row_bound P (paperCenteredPrimeBands_prime _ _ _)
    (paperCenteredPrimeBands_disjoint _ _ _ (Real.rpow_nonneg hLp.le _) (zero_le_one.trans hW))
    Q Qp actualPaddingCoefficient active L K W extra h (progressionEdgeGate h l b)
    keep F G hF hG hLp (Real.exp_pos _).le (zero_le_one.trans hW)
    (fun q _ => actualPaddingCoefficient_nonneg q) hV n
  calc
    _ ≤ (∑e : paperDirectedEdges W L,
        ‖edge e n (n+(h*e.2.val*graphTupleProduct W L e.1:ℕ))‖)/L := by
      rw [sum_div]
      apply sum_le_sum
      intro e _
      rw [paperDirectedEdgeActiveStep,paperDirectedEdgeEqRetained,norm_div,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hLp]
      apply div_le_div_of_nonneg_right _ hLp.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (hξ (graphTupleProduct W L e.1) e.2.val) (norm_nonneg _)
    _ ≤ (K*(5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L)/L :=
      div_le_div_of_nonneg_right hb hLp.le
    _ = _ := by dsimp only [K]; ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeEqRetained
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeInactive
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeSupport
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeActiveStep
#print axioms LambertDigits.Foundations.Analytic.paperDirectedStepBound
#print axioms LambertDigits.Foundations.Analytic.paperDirectedEdgeRow

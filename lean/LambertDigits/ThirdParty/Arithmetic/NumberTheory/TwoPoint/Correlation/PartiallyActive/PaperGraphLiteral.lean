/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphData

/-! # Exact entries of the one-bin matrix in  Lemma E.9

These are finite identifications. They remove the redundant internal bin
cut and keep the full rho, the witness deletion, and the lower progression
endpoint exactly as printed in the paper.
-/
noncomputable section
set_option maxHeartbeats 1000000
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the numerical product represented by a tuple copy. -/
abbrev graphTupleProduct (W L : ℝ) (d : graphTuples W L) : ℕ := ∏ i, (d i).val

/-- Paper: as:graph (Lemma E.9), two tuple copies agree exactly when their numerical products agree. -/
theorem graphTupleProduct_injective (W L : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W) :
    Function.Injective (graphTupleProduct W L) :=
  primeTuple_injective (paperCenteredPrimeBands_prime _ _ _)
    (paperCenteredPrimeBands_disjoint _ _ _
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW))

/-- Paper: as:graph (Lemma E.9), all tuple products are positive. -/
theorem graphTupleProduct_pos (W L : ℝ) (d : graphTuples W L) :
    0 < graphTupleProduct W L d := by
  apply Finset.prod_pos
  intro i _
  exact (paperCenteredPrimeBands_prime _ _ _ i _ (d i).property).pos

/-- Paper: as:graph (Lemma E.9), the literal increasing matrix U_d. -/
def graphForwardMatrix (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) (d : graphTuples W L) :
    Matrix (Fin ⌈Real.exp (103*L)⌉₊) (Fin ⌈Real.exp (103*L)⌉₊) ℂ :=
  forwardPhaseMatrix (fun i => (i.val : ℤ))
    (boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100*Real.log L⌋₊)
    (graphTupleProduct W L) h
    (fun d n m => progressionEdgeGate h l b (graphTupleProduct W L d)
      (n+progressionOrigin) (m+progressionOrigin))
    (fun t n => graphWeight h W L η j hh hL hW hshift t (n+arithmeticOrigin))
    (fun d q => ξ (graphTupleProduct W L d) q) d

/-- Paper: as:graph (Lemma E.9), the actual U_d has zero entries on and below the diagonal. -/
theorem graphForwardMatrix_strictUpper (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) (d : graphTuples W L)
    (i k : Fin ⌈Real.exp (103*L)⌉₊) (hki : k ≤ i) :
    graphForwardMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d i k = 0 := by
  apply forwardPhaseMatrix_eq_zero_of_le _ _ _ h _ _ _ hh
    (graphTupleProduct_pos W L)
  · intro q hq
    exact retainedPrimeDivisor_pos _ (fun _ hp => truncatedPaddingSupply_prime hp)
      (mem_filter.mp hq).1
  · exact_mod_cast hki

/-- Paper: as:graph (Lemma E.9), the physical block matrix is literally 1[d≠d′](U+U*)[d′]. -/
theorem graphMatrix_literal_blocks (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) :
    graphMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin =
      blockPhaseMatrix (fun d =>
        graphForwardMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d +
        (graphForwardMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin d).conjTranspose) := by
  exact graphMatrix_eq_block h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin

/-- Paper: as:graph (Lemma E.9), an increasing edge uses its lower endpoint in the progression test. -/
theorem graphProgressionGate_on_edge (h l b d q : ℕ) (hh : 0 < h)
    (hd : 0 < d) (hq : 0 < q) (n r : ℤ) :
    progressionEdgeGate h l b d (n+r) (n+(h*q*d : ℕ)+r) ↔
      Int.ModEq (l : ℤ) (n+r) (b*q*d : ℕ) := by
  simpa only [add_assoc, add_comm, add_left_comm] using
    progressionEdgeGate_on_edge h l b d q hh hd hq (n+r)

/-- Paper: as:graph (Lemma E.9), finite expansion of a masked increasing edge, before identifying the full bin cut. -/
theorem maskedForwardWeight_literal (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (d q : ℕ) (n : ℤ) :
    maskedSignedIntegerWeight Q u eligible g center L K extra h keep ⟨true,d,q⟩ n =
      if q ∈ Q ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
          (keep n ∧ integerEdgeKeep Q u (eligible d) g L K (extra d) n) ∧
          (keep (n+(h*q*d : ℕ)) ∧ integerEdgeKeep Q u (eligible d) g L K (extra d) (n+(h*q*d : ℕ)))
      then L*u q*center d n/(g n*g (n+(h*q*d : ℕ))) else 0 := by
  by_cases hn : keep n <;> by_cases hm : keep (n+(h*q*d : ℕ)) <;>
    simp only [Nat.cast_mul] at hm <;>
    simp [maskedSignedIntegerWeight, signedIntegerWeight, directedIntegerEdge,
      SignedStep.displacement, vertexIndicator, hn, hm, Nat.cast_mul,
      and_assoc, and_left_comm, and_comm]

/-- Paper: as:graph (Lemma E.9), exactly the two numerical padding cuts and witness survival. -/
def graphVertexKeep (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (d : ℕ) (n : ℤ) : Prop :=
  paperPaddingExtra (truncatedPaddingSupply L) L (Real.exp (4*primeSupplyCount W L)) η j d n ∧
    ¬ProhibitedSite h ⌊L ^ (1/10 : ℝ)⌋₊
      (fun d q => (d,q) ∈ (graphFamily h W L η j hh hL hW hshift).pairs) n

/-- Paper: as:graph (Lemma E.9), the survival predicate uses the full unrestricted rho, not a capped divisor sum. -/
theorem graphVertexKeep_literal (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (hη : 0 < η) (d : ℕ) (n : ℤ) :
    graphVertexKeep h W L η j hh hL hW hshift d n ↔
      actualPaddingDegreeCut (truncatedPaddingSupply L) L n ∧
      integerPaddingBinMass (truncatedPaddingSupply L) n η (Real.log d) j ≤
        Real.exp (4*primeSupplyCount W L) / L ∧
      ¬ProhibitedSite h ⌊L ^ (1/10 : ℝ)⌋₊
        (fun d q => (d,q) ∈ (graphFamily h W L η j hh hL hW hshift).pairs) n := by
  rw [graphVertexKeep, paperPaddingExtra_literal _
    (fun _ hp => truncatedPaddingSupply_prime hp) _ _ _ _ _ _ hη]
  exact and_assoc

/-- Paper: as:graph (Lemma E.9), the exact real factor on an eligible increasing numerical edge. -/
theorem graphWeight_forward_on_eligible (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (hη : 0 < η) (d q : ℕ) (n : ℤ)
    (hpair : (d,q) ∈ (graphFamily h W L η j hh hL hW hshift).pairs) :
    graphWeight h W L η j hh hL hW hshift ⟨true,d,q⟩ n =
      if (q : ℤ) ∣ n ∧ graphVertexKeep h W L η j hh hL hW hshift d n ∧
          graphVertexKeep h W L η j hh hL hW hshift d (n+(h*q*d : ℕ))
      then L * actualPaddingCoefficient q * centeredTuple d.primeFactors n /
        Real.sqrt (actualPaddingWeight (truncatedPaddingSupply L) n *
          actualPaddingWeight (truncatedPaddingSupply L) (n+(h*q*d : ℕ)))
      else 0 := by
  let data := graphFamily h W L η j hh hL hW hshift
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100*Real.log L⌋₊
  let K := Real.exp (4*primeSupplyCount W L)
  have hpairs := (mem_primeFamilyPairs.mp hpair)
  have hq : q ∈ Q := mem_filter.mpr ⟨hpairs.2.1,hpairs.2.2.1⟩
  have he (q' : ℕ) (hq' : (d,q') ∈ data.pairs) : actualPaddingBin η (Real.log d) j q' :=
    (mem_primeFamilyPairs.mp hq').2.2.2.2.2.1
  have hkeep (m : ℤ) := integerEdgeKeep_paperPaddingExtra Qp Q
    (fun _ hp => truncatedPaddingSupply_prime hp) (filter_subset _ _)
    (fun q' => (d,q') ∈ data.pairs) L K η j d m hη he
  unfold graphWeight
  rw [maskedForwardWeight_literal]
  have hpair' : (d,q) ∈ data.pairs := hpair
  rw [hkeep n, hkeep (n+(h*q*d : ℕ))]
  dsimp only [Q, Qp] at hq
  dsimp only [data] at hpair'
  simp only [hq, hpair', true_and]
  have hden : actualPaddingVertex Qp n * actualPaddingVertex Qp (n+(h*q*d : ℕ)) =
      Real.sqrt (actualPaddingWeight Qp n * actualPaddingWeight Qp (n+(h*q*d : ℕ))) :=
    (Real.sqrt_mul (zero_le_one.trans (actualPaddingWeight_one_le Qp n)) _).symm
  rw [hden]
  simp only [graphVertexKeep, data, Qp, K, and_assoc, and_left_comm, and_comm]

/-- Paper: as:graph (Lemma E.9), ineligible numerical edges have exactly zero weight. -/
theorem graphWeight_forward_eq_zero_of_not_eligible (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (d q : ℕ) (n : ℤ)
    (hpair : (d,q) ∉ (graphFamily h W L η j hh hL hW hshift).pairs) :
    graphWeight h W L η j hh hL hW hshift ⟨true,d,q⟩ n = 0 := by
  unfold graphWeight
  rw [maskedForwardWeight_literal]
  simp only [hpair, false_and, and_false, ↓reduceIte]

#print axioms graphTupleProduct_injective
#print axioms graphTupleProduct_pos
#print axioms graphForwardMatrix_strictUpper
#print axioms graphMatrix_literal_blocks
#print axioms graphProgressionGate_on_edge
#print axioms maskedForwardWeight_literal
#print axioms graphVertexKeep_literal
#print axioms graphWeight_forward_on_eligible
#print axioms graphWeight_forward_eq_zero_of_not_eligible
end LambertDigits.Correlation.Construction.ComplexGraph

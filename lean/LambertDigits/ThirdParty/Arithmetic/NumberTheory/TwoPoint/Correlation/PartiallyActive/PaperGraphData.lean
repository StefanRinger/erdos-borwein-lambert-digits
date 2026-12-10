/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPhysicalMatrix
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPaddingCuts
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ProgressionGateOnEdge
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualBlockTrace

/-! # The literal one-bin complex graph of  Lemma E.9
-/
noncomputable section
set_option maxHeartbeats 1000000
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), exactly one retained numerical bin. -/
def graphEligible (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧ j ∈ paddingBinIndices L η ∧
    actualPaddingBin η (Real.log d) j q ∧ 0 < d ∧ 0 < q

/-- Paper: as:graph (Lemma E.9), the literal bin meets the existing numerical pair budget. -/
theorem graphEligible_allowed {L η : ℝ} (hη : 0 < η) (j : ℤ) (d q : ℕ)
    (he : graphEligible L η j d q) : PaddingPairEligible L η d q := by
  refine ⟨he.1, ?_⟩
  have heq : paddingBin η 0 (Real.log (d * q : ℕ)) = j := by
    apply (paddingBin_eq_iff η 0 (Real.log (d * q : ℕ)) j hη).mpr
    have hd : (0 : ℝ) < d := by exact_mod_cast he.2.2.2.1
    have hq : (0 : ℝ) < q := by exact_mod_cast he.2.2.2.2
    rw [Nat.cast_mul, Real.log_mul hd.ne' hq.ne']
    simpa only [actualPaddingBin, zero_add, add_comm] using he.2.2.1
  rw [heq]
  exact he.2.1

/-- Paper: as:graph (Lemma E.9), no restriction beyond the literal degree and bin is added. -/
theorem graphEligible_literal {L η : ℝ} (j : ℤ) {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    graphEligible L η j d q ↔
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧ j ∈ paddingBinIndices L η ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [graphEligible, actualPaddingBin, hd, hq, and_self, and_true,
    Nat.cast_mul, Real.log_mul hd'.ne' hq'.ne', add_comm (Real.log (d : ℝ))]

/-- Paper: as:graph (Lemma E.9), the actual tuple copies. -/
abbrev graphTuples (W L : ℝ) :=
  (i : Fin (primeSupplyCount W L)) →
    paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) i

/-- Paper: as:graph (Lemma E.9), the actual block of `ceil(exp(103L))` sites. -/
abbrev graphVertices (W L : ℝ) := graphTuples W L × Fin ⌈Real.exp (103 * L)⌉₊

/-- Paper: as:graph (Lemma E.9), the exact positive minimal-word catalogue for one bin. -/
def graphFamily (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    ProhibitedPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊ :=
  paperTraceFamily h W L (graphEligible L η j) hL hW
    (paperPrimeCanonicalExclusion h W L hh hL hW hshift)

/-- Paper: as:graph (Lemma E.9), the real arithmetic edge weight with the full `ρ_j` cut. -/
def graphWeight (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    SignedStep → ℤ → ℝ :=
  let data := graphFamily h W L η j hh hL hW hshift
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  maskedSignedIntegerWeight Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
    (actualPaddingVertex Qp) (fun d => centeredTuple d.primeFactors)
    L (Real.exp (4 * primeSupplyCount W L))
    (paperPaddingExtra Qp L (Real.exp (4 * primeSupplyCount W L)) η j) h
    (fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) n)

/-- Paper: as:graph (Lemma E.9), reflection leaves the real arithmetic edge weight unchanged. -/
theorem graphWeight_flip (h : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (t : SignedStep) (n : ℤ) :
    graphWeight h W L η j hh hL hW hshift t.flip (n + t.displacement h) =
      graphWeight h W L η j hh hL hW hshift t n :=
  by
    unfold graphWeight
    exact maskedSignedIntegerWeight_flip _ _ _ _ _ _ _ _ h _ t n

/-- Paper: as:graph (Lemma E.9), the actual complex matrix; arithmetic and progression
origins are separate coordinates precisely for the independent product law. -/
def graphMatrix (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) :
    Matrix (graphVertices W L) (graphVertices W L) ℂ :=
  let Q := boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊
  let tuple := fun d : graphTuples W L => ∏ i, (d i).val
  physicalPhaseMatrix (primeBlockEmbedding ⌈Real.exp (103 * L)⌉₊) Q tuple h
    (fun d n m => progressionEdgeGate h l b (tuple d) (n + progressionOrigin) (m + progressionOrigin))
    (fun t n => graphWeight h W L η j hh hL hW hshift t (n + arithmeticOrigin))
    (edgePhase Q (fun d q => ξ (tuple d) q))

/-- Paper: as:graph (Lemma E.9), the progression gate is frozen on a fixed origin class. -/
theorem graphMatrix_freeze (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (a : ℤ) (x : ℕ) :
    graphMatrix h l b W L η j hh hL hW hshift ξ
        (a + (l : ℤ) * (x : ℤ)) (a + (l : ℤ) * (x : ℤ)) =
      graphMatrix h l b W L η j hh hL hW hshift ξ (a + (l : ℤ) * (x : ℤ)) a := by
  have he : (fun (d : graphTuples W L) (n m : ℤ) =>
      progressionEdgeGate h l b (∏ i, (d i).val) (n + (a + l * x)) (m + (a + l * x))) =
      (fun (d : graphTuples W L) (n m : ℤ) =>
      progressionEdgeGate h l b (∏ i, (d i).val) (n + a) (m + a)) := by
    funext d n m
    exact propext (progressionEdgeGate_freeze h l b _ n m a x)
  unfold graphMatrix
  dsimp only
  rw [he]

/-- Paper: as:graph (Lemma E.9), the literal matrix is exactly `H[d,d']=1[d≠d'](U+U*)[d']`. -/
theorem graphMatrix_eq_block (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ) :
    graphMatrix h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin =
      let Q := boundedPaddingDivisors (truncatedPaddingSupply L) ⌊100 * Real.log L⌋₊
      let tuple := fun d : graphTuples W L => ∏ i, (d i).val
      blockPhaseMatrix (hermitianPhaseMatrix (fun i : Fin ⌈Real.exp (103 * L)⌉₊ => (i.val : ℤ))
        Q tuple h
        (fun d n m => progressionEdgeGate h l b (tuple d) (n + progressionOrigin) (m + progressionOrigin))
        (fun t n => graphWeight h W L η j hh hL hW hshift t (n + arithmeticOrigin))
        (fun d q => ξ (tuple d) q)) := by
  symm
  apply blockPhaseMatrix_eq_physical
  · intro d n m
    exact progressionEdgeGate_symmetric h l b _ _ _
  · intro t n
    simpa only [add_assoc, add_comm, add_left_comm] using
      graphWeight_flip h W L η j hh hL hW hshift t (n + arithmeticOrigin)

#check @graphEligible
#print axioms graphEligible
#check @graphEligible_allowed
#print axioms graphEligible_allowed
#check @graphEligible_literal
#print axioms graphEligible_literal
#check @graphTuples
#print axioms graphTuples
#check @graphVertices
#print axioms graphVertices
#check @graphFamily
#print axioms graphFamily
#check @graphWeight
#print axioms graphWeight
#check @graphWeight_flip
#print axioms graphWeight_flip
#check @graphMatrix
#print axioms graphMatrix
#check @graphMatrix_freeze
#print axioms graphMatrix_freeze
#check @graphMatrix_eq_block
#print axioms graphMatrix_eq_block
end LambertDigits.Correlation.Construction.ComplexGraph

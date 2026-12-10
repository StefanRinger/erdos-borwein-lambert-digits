/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphData
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.GraphMomentConstants
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPaperInterval

/-! # The literal complex graph under the independent product law -/
noncomputable section
set_option maxHeartbeats 1000000
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the prescribed bound with one absolute base. -/
def graphMomentBound (W L : ℝ) : ℝ :=
  (Real.exp (4 * primeSupplyCount W L) *
    (absoluteGraphConstant * Real.sqrt W) ^ primeSupplyCount W L) ^ (2 * ⌊L⌋₊)

/-- Paper: as:graph (Lemma E.9), the independent selected-prime and modulo-`l` product mean. -/
def graphProductMoment (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W) (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) : ℝ :=
  let data := graphFamily h W L η j hh hL hW hshift
  let hB := paperTraceFamily_residue_bound h W L (graphEligible L η j) hL hW
    (paperPrimeCanonicalExclusion h W L hh hL hW hshift)
  uniformAverage (fun r : Fin l => (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun z =>
    matrixHilbertSchmidtSq (graphMatrix h l b W L η j hh hL hW hshift ξ
      (data.residueOrigin z) (r.val : ℤ) ^ ⌊L⌋₊)))

/-- Paper: as:graph (Lemma E.9), the literal product-law moment for arbitrary fixed numerical phases. -/
theorem eventually_graphProductMoment (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
      (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hL : 1 ≤ L)
      (η : ℝ) (hη : 0 < η) (_hηone : η ≤ 1) (j : ℤ)
      (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      graphProductMoment h l b W L η j hh hL hW hshift ξ ≤ graphMomentBound W L := by
  filter_upwards [eventually_paper_prime_matrix_trace W hW,
    eventually_paperPrimePoolMasses W hW] with L ht hm
  intro h l b hh hl hshift hL η hη hηone j ξ hξ
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let tuple := fun d : graphTuples W L => ∏ i, (d i).val
  have hbase := ht h hh hshift hL η hη hηone (graphEligible L η j)
    (graphEligible_allowed hη j)
    (paperPaddingExtra Qp L (Real.exp (4 * J)) η j)
    (paperPaddingExtra_residue_congr Qp L (Real.exp (4 * J)) η j)
    (graphVertices W L) (primeBlockEmbedding ⌈Real.exp (103 * L)⌉₊)
    (primeBlockEmbedding_injective ⌈Real.exp (103 * L)⌉₊)
    (paperPrimeBlockDimension W L hW hL)
  have he := graphMoment_absorbs_errors W L J ⌊L⌋₊ hW hm.1
    ((Nat.one_le_floor_iff L).mpr hL)
  have hconst :
      (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) ≤
        graphMomentBound W L := by
    change _ ≤ (Real.exp (4 * J) * (absoluteGraphConstant * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊)
    nlinarith [pow_nonneg
      (show 0 ≤ Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J by positivity) (2 * ⌊L⌋₊)]
  unfold graphProductMoment
  rw [← FiniteLaw.uniform_average]
  calc
    _ ≤ (FiniteLaw.uniform (Fin l)).average (fun _ => graphMomentBound W L) := by
      apply FiniteLaw.average_mono
      intro r
      exact (hbase (fun d n m => progressionEdgeGate h l b (tuple d)
          (n + (r.val : ℤ)) (m + (r.val : ℤ)))
        (edgePhase Q (fun d q => ξ (tuple d) q))
        (norm_edgePhase_le_one Q _ (fun d q => hξ (tuple d) q))).trans hconst
    _ = _ := FiniteLaw.average_const _ _

/-- Paper: as:graph (Lemma E.9), the integer moment on one origin progression, before harmless base enlargement. -/
theorem eventually_graphProgressionMoment (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixHilbertSchmidtSq
        (graphMatrix h l b W L η j hh hL hW hshift ξ
          (a + (l : ℤ) * (x.val : ℤ)) (a + (l : ℤ) * (x.val : ℤ)) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * primeSupplyCount W L) *
          (2 * Real.exp 150 * Real.sqrt W) ^ primeSupplyCount W L) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, ht⟩ := eventually_paper_interval_matrix hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [ht W hW] with L ht
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hN
  simp_rw [graphMatrix_freeze]
  exact ht h hh hshift l hl hlsmall hL η hη hηone (graphEligible L η j)
    (graphEligible_allowed hη j)
    (paperPaddingBinMask (truncatedPaddingSupply L) L (Real.exp (4 * primeSupplyCount W L)) η j)
    (fun d n m => progressionEdgeGate h l b (∏ i, (d i).val) (n + a) (m + a))
    (edgePhase _ (fun d q => ξ (∏ i, (d i).val) q))
    (norm_edgePhase_le_one _ _ (fun d q => hξ (∏ i, (d i).val) q)) a N hN

#check @graphMomentBound
#print axioms graphMomentBound
#check @graphProductMoment
#print axioms graphProductMoment
#check @eventually_graphProductMoment
#print axioms eventually_graphProductMoment
#check @eventually_graphProgressionMoment
#print axioms eventually_graphProgressionMoment
end LambertDigits.Correlation.Construction.ComplexGraph

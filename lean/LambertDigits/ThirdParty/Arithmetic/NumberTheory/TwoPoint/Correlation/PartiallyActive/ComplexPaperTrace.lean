/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexUniformTrace
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingWeights

/-! # The uniform complex product moment for the exact prime supplies

The extra padding cut remains an arbitrary residue-dependent predicate.
This includes the full, untruncated bin-density cut in the manuscript.
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), exact supplies with arbitrary padding-residue cuts and phases.
-/
theorem eventually_paper_prime_matrix_trace
    (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
      (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Qp := truncatedPaddingSupply L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := paperPrimeCanonicalExclusion h W L hh hL hW hshift
      let data := paperTraceFamily h W L eligible hL hW hexclude
      let B := ⌊Real.exp L⌋₊
      let hB := paperTraceFamily_residue_bound h W L eligible hL hW hexclude
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      ∀ (extra : ℕ → ℤ → Prop),
      (∀ d n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) extra h keep
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ (ζ : ((j : Fin J) → P j) × (Q × Bool) → ℂ), (∀ e, ‖ζ e‖ ≤ 1) →
      (data.residueLaw B hB).average (fun r => matrixHilbertSchmidtSq
        (physicalPhaseMatrix embed Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + data.residueOrigin r)) ζ ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_matrix_trace_uniform 101 W (by norm_num) hW,
    eventually_paperPrimePoolMasses W hW] with L htrace hmasses
  intro h hh hshift hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := paperCenteredPrimeBands A W J
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := paperPrimeCanonicalExclusion h W L hh hL hW hshift
  let data := paperTraceFamily h W L eligible hL hW hexclude
  let hB := paperTraceFamily_residue_bound h W L eligible hL hW hexclude
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL
  have hP (j : Fin J) : P j ⊆ data.P := paperCenteredPrimeBand_subset_pool A W J j
  have hdegree := prime_trace_degree_budget W L hW hL
  have hep := prime_trace_endpoints L hL
  have hq (q : ℕ) (hq : q ∈ Q) : q ∈ retainedPrimeDivisors Qp := (mem_filter.mp hq).1
  intro extra hextra V _ _ embed hinj hdim gate ζ hζ
  apply htrace h hh hshift J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ ⌈Real.exp A⌉₊
    ⌊Real.exp L⌋₊ ⌊Real.exp (100 * L + 1)⌋₊ ⌊Real.exp (2 * L)⌋₊ data hB P Q hP
    hmasses.1 hdegree.1
    (fun j => (hmasses.2.1 j).1) (fun j => (hmasses.2.1 j).2.1)
    (fun j => (hmasses.2.1 j).2.2)
    hmasses.2.2.1 hmasses.2.2.2.2.1 hmasses.2.2.2.2.2 hdegree.2
    (paperCenteredPrimeBands_prime A W J) (paperCenteredPrimeBands_disjoint A W J hA.le (by linarith))
    (fun p hp => Nat.ceil_le.mpr (paperCenteredPrimePool_bounds A W L J hA.le (by linarith) hend hp).1)
    (fun p hp => hB p (mem_union_left _ hp))
    hep.1 hep.2.1 hep.2.2.1 hep.2.2.2.1 hep.2.2.2.2
    (fun dq hdq => paperPrimeFamily_padding_upper h J ⌊100 * Real.log L⌋₊
      A W L η eligible hA.le (by linarith) hexclude hη hηone he hdq)
    (fun w j => paperPrimeTupleComplementUpper hA hW hend w j)
    (fun q hqQ => retainedPrimeDivisor_squarefree Qp (fun _ hp => truncatedPaddingSupply_prime hp) (hq q hqQ))
    (fun q hqQ => retainedPrimeDivisor_factors Qp (fun _ hp => truncatedPaddingSupply_prime hp) (hq q hqQ))
    actualPaddingCoefficient (actualPaddingVertex Qp) (Real.exp (4 * J))
    (fun d q => (d, q) ∈ data.pairs) extra
    actualPaddingCoefficient_nonneg (fun _ => le_rfl)
    (fun n => by rw [actualPaddingVertex_sq]; exact actualPaddingWeight_one_le Qp n)
    (Real.one_le_exp (by positivity))
    (actualPaddingVertex_residue_congr Qp)
    hextra
    V embed hinj hdim gate (fun _ _ hp => hp) ζ hζ

#check @eventually_paper_prime_matrix_trace
#print axioms eventually_paper_prime_matrix_trace
end LambertDigits.Correlation.Construction.ComplexGraph

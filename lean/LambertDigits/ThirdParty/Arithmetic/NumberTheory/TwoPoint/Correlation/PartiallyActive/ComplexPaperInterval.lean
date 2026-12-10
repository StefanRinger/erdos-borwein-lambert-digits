/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPaperTrace
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPaperComparison
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphBudgets
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.TraceIntervalError
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualBlockTrace

/-! # The uniform complex graph moment on arbitrary integer-origin progressions -/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the full-state-cut complex moment for all integer interval starts. -/
theorem eventually_paper_interval_matrix (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (l : ℕ), 0 < l → (l : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Qp := truncatedPaddingSupply L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := paperPrimeCanonicalExclusion h W L hh hL hW hshift
      let data := paperTraceFamily h W L eligible hL hW hexclude
      ∀ mask : ℕ → (Qp → Bool) → Prop,
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (paddingMaskExtra Qp L mask) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ (ζ : ((j : Fin J) → P j) × (Q × Bool) → ℂ), (∀ e, ‖ζ e‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixHilbertSchmidtSq
        (physicalPhaseMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
          Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + (a + (l : ℤ) * (x.val : ℤ)))) ζ ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := eventually_paper_word_comparison hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  have hword := hword W hW
  filter_upwards [hword, eventually_paper_prime_matrix_trace W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro h hh hshift l hl hlsmall hL η hη hηone eligible he
  have hword := hword h hh hshift l hl hlsmall
  have htrace := htrace h hh hshift
  dsimp only
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := paperPrimeCanonicalExclusion h W L hh hL hW hshift
  let data := paperTraceFamily h W L eligible hL hW hexclude
  let hB := paperTraceFamily_residue_bound h W L eligible hL hW hexclude
  intro mask
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (paddingMaskExtra Qp L mask) h
    (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := primeBlockEmbedding M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := paperCenteredPrimeBands_prime (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := paperCenteredPrimeBands_disjoint (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := paperCenteredPrimeBand_subset_pool _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    retainedPrimeDivisor_squarefree Qp (fun _ hp => truncatedPaddingSupply_prime hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    retainedPrimeDivisor_factors Qp (fun _ hp => truncatedPaddingSupply_prime hp) (mem_filter.mp hq).1
  intro gate ζ hζ a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := physicalMatrix_moment_comparison embed
    (primeBlockEmbedding_injective M) Q tuple h gate weight
    (maskedSignedIntegerWeight_flip Q actualPaddingCoefficient _ _ _ _ _ _ h _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => a + (l : ℤ) * (x.val : ℤ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ζ hζ ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := trace_interval_error_le_one L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (paperPrimeBlockDimension W L hW hL)
      (actual_prime_alphabet_size W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he
      (paddingMaskExtra Qp L mask) (paddingMaskExtra_residue_congr Qp L mask)
      V embed (primeBlockEmbedding_injective M) (paperPrimeBlockDimension W L hW hL)
      gate ζ hζ
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := closedTraceEncoding Q (b, c)
    have hclosed : wordDisplacement h (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [closedTraceEncoding_word]
      exact integer_closed_word_displacement Q tuple h (embed i) b c hend
    have ht := data.residue_average_translate hB
      (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)))
      (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (paddingMaskExtra Qp L mask)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (paddingMaskExtra_residue_congr Qp L mask)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        scalarWalkProduct h weight ((embed i).2 + data.residueOrigin r)
          (integerClosedWordCode Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          scalarWalkProduct h weight (data.residueOrigin r)
            (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    have hperiod : ∀ n m : ℤ,
        (∀ p ∈ data.P ∪ data.Q, (n : ZMod p) = (m : ZMod p)) →
        scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)) =
          scalarWalkProduct h weight m (integerClosedWordCode Q tuple (b, c)) := by
      intro n m hnm
      exact scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (paddingMaskExtra Qp L mask)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (paddingMaskExtra_residue_congr Qp L mask)
          b c t ht z z' (fun p => hz p.val p.property)) n m hnm
    obtain ⟨start, hstart⟩ := exists_nat_affine_average_eq (data.P ∪ data.Q)
      (fun p hp => data.prime ⟨p, hp⟩)
      (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)))
      hperiod ((embed i).2 + a) l
    have hw := hword hL η hη hηone eligible he mask enc.2.1 enc.1 enc.2.2 hclosed
      start N hN
    rw [closedTraceEncoding_word] at hw
    rw [FiniteLaw.uniform_average, havg]
    have heq : uniformAverage (fun x : Fin N => scalarWalkProduct h weight
        ((embed i).2 + (a + (l : ℤ) * (x.val : ℤ)))
        (integerClosedWordCode Q tuple (b, c))) =
      uniformAverage (fun x : Fin N => scalarWalkProduct h weight
        ((start + l * x.val : ℕ) : ℤ) (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_assoc] using hstart N
    rw [heq]
    simpa only [Nat.cast_add, Nat.cast_mul] using hw

#check @eventually_paper_interval_matrix
#print axioms eventually_paper_interval_matrix
end LambertDigits.Correlation.Construction.ComplexGraph

/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingCanonical
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualAffineCompression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ProjectedGraphTesting
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingPolarization

/-! # Full padding: from the finite moment to the test with two vectors
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

theorem eventually_fullPadding_interval_matrix
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
      let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := eventually_fullPadding_word_comparison hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  have hword := hword W hW
  filter_upwards [hword, eventually_fullPadding_block_trace hprime W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro h hh hshift hL η hη hηone eligible he
  have hword := hword h hh hshift
  have htrace := htrace h hh hshift
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (fun _ => actualPaddingDegreeCut Qp L) h
    (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := primeBlockEmbedding M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := centeredPrimeBands_prime ∅ (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint ∅ (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool ∅ _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := physicalMatrix_moment_comparison embed
    (primeBlockEmbedding_injective M) Q tuple h gate weight
    (maskedSignedIntegerWeight_flip Q actualPaddingCoefficient _ _ _ _ _ _ h _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => (a + x.val : ℕ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := trace_interval_error_le_one L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (actual_prime_block_dimension ∅ W L hW hL)
      (actual_prime_alphabet_size ∅ W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he gate
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := closedTraceEncoding Q (b, c)
    have hclosed : wordDisplacement h (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [closedTraceEncoding_word]
      exact integer_closed_word_displacement Q tuple h (embed i) b c hend
    have hw := hword hL η hη hηone eligible he enc.2.1 enc.1 enc.2.2 hclosed
      (a + i.2.val) N hN
    rw [closedTraceEncoding_word] at hw
    have ht := data.residue_average_translate hB
      (fun n => scalarWalkProduct h weight n (integerClosedWordCode Q tuple (b, c)))
      (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        scalarWalkProduct h weight ((embed i).2 + data.residueOrigin r)
          (integerClosedWordCode Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          scalarWalkProduct h weight (data.residueOrigin r)
            (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    rw [FiniteLaw.uniform_average]
    rw [havg]
    simpa only [embed, primeBlockEmbedding, Nat.cast_add, Nat.cast_mul,
      add_assoc, add_left_comm (a : ℤ)] using hw

theorem eventually_fullPadding_spectral_tail
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
      let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      let matrix := fun c : ℤ => shiftMatrix
        (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + c)))
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J)) <
          realMatrixSpectralRadius (matrix (a + x.val : ℕ)) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htrace⟩ := eventually_fullPadding_interval_matrix hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  have htrace := htrace W hW
  filter_upwards [htrace] with L htrace
  intro h hh hshift hL η hη hηone eligible he
  have htrace := htrace h hh hshift
  dsimp only
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hk : 0 < ⌊L⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr (by simpa using hL)
  have hsqrt : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have hbase : 1 ≤ Real.exp (4 * (primeSupplyCount W L : ℝ)) *
      (2 * Real.exp 150 * Real.sqrt W) ^ primeSupplyCount W L := by
    have hinner : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by
      have hx : 1 ≤ 2 * Real.exp 150 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 150 by norm_num)]
      simpa only [one_mul] using mul_le_mul hx hsqrt zero_le_one (by positivity)
    simpa only [one_mul] using mul_le_mul
      (Real.one_le_exp (show 0 ≤ 4 * (primeSupplyCount W L : ℝ) by positivity))
      (one_le_pow₀ hinner) zero_le_one (Real.exp_pos _).le
  have hm := htrace hL η hη hηone eligible he gate a N hN
  rw [← FiniteLaw.uniform_average] at hm
  have ht := (FiniteLaw.uniform (Fin N)).matrix_spectral_tail_add_one _ ⌊L⌋₊ hk _ hbase hm
  simpa only [FiniteLaw.probability, FiniteLaw.uniform_average] using ht

theorem eventually_fullPadding_compression
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
      let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        3 * (Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) <
        ‖primeBlockCompression P ⌈Real.exp (103 * L)⌉₊ Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + x.val : ℕ)‖ then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htail⟩ := eventually_fullPadding_spectral_tail hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  have htail := htail W hW
  filter_upwards [htail, hprime.eventually_actual_pool_masses ∅ W hW] with L htail hmass
  intro h hh hshift hL η hη hηone eligible he
  have htail := htail h hh hshift
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let M := ⌈Real.exp (103 * L)⌉₊
  have hbounds := actual_spectral_scale_bounds J K W (Real.exp_pos _).le hW
  have hprimeP := centeredPrimeBands_prime ∅ (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint ∅ (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate a N hN
  have ht := htail hL η hη hηone eligible he (fun d n m => gate (∏ j, (d j).val) n m) a N hN
  apply le_trans _ ht
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hr : R < realMatrixSpectralRadius
      (shiftMatrix (primeBlockEmbedding (P := P) M)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h
          (fun d n m => gate (∏ j, (d j).val) n m)
          (fun t n => maskedSignedIntegerWeight Q actualPaddingCoefficient
            (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
            (fun d => centeredTuple d.primeFactors) L K
            (fun _ => actualPaddingDegreeCut Qp L) h keep t
            (n + (a + x.val : ℕ)))))
  · change (if _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_left hr]
    split_ifs <;> norm_num
  · have hc := prime_physical_compression P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp hij)) Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h gate hgate keep (a + x.val : ℕ)
      (by linarith) (Real.exp_pos _).le (fun q _ => actualPaddingCoefficient_nonneg q)
      (actualPaddingVertex_pos Qp) hV R hbounds.1 hbounds.2.1 hbounds.2.2
      (le_of_not_gt hr)
    change ‖primeBlockCompression P M Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h gate keep (a + x.val : ℕ)‖ ≤ 3 * R at hc
    change (if 3 * R < _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_right (not_lt.mpr hc), ite_eq_right hr]

theorem eventually_fullPadding_testing
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
      let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ f : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + (a + x.val : ℕ)) f
        ‖inner ℂ v (primeBlockCompression P M Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + x.val : ℕ) v)‖) ≤
        (3 * R) * (2 * M * paddingTiltNormalizer Qp) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨Ac, hAc, hcomp⟩ := eventually_fullPadding_compression hprime hBr
  obtain ⟨Av, hAv, hnorm⟩ := hBr.eventually_padding_test_norm
  refine ⟨Ac + Av, by omega, ?_⟩
  intro W hW
  have hcomp := hcomp W hW
  filter_upwards [hcomp, hnorm, hprime.eventually_actual_pool_masses ∅ W hW]
    with L hcomp hnorm hmass
  intro h hh hshift hL η hη hηone eligible he
  have hcomp := hcomp h hh hshift
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hprimeP := centeredPrimeBands_prime ∅ (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint ∅ (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate f hf a N hN
  have hNc : Real.exp (L ^ Ac / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right Ac Av)) (by norm_num))).trans hN
  have hNv : Real.exp (L ^ Av / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left Av Ac)) (by norm_num))).trans hN
  have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let T (x : Fin N) := primeBlockCompression P M Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep (a + x.val : ℕ)
  let v (x : Fin N) := paddingTestVector Qp L
    (fun i : Fin M => (i.val : ℤ) + (a + x.val : ℕ)) f
  have hb := hcomp hL η hη hηone eligible he gate hgate a N hNc
  have hv := hnorm Qp (fun p hp => paddingPrimeSupply_prime hp)
    (fun p hp => paddingPrimeSupply_bounds ∅ L hp) (fun i : Fin M => (i.val : ℤ)) f hf a N hNv
  have hv' : uniformAverage (fun x : Fin N => ‖v x‖ ^ 2) ≤
      2 * M * paddingTiltNormalizer Qp := by
    simpa only [v, add_comm ((a + _ : ℕ) : ℤ), Fintype.card_fin] using hv
  have htest := (FiniteLaw.uniform (Fin N)).average_operator_test T v
    (3 * R) ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L))
    (2 * M * paddingTiltNormalizer Qp) (Real.exp (-(2 * ⌊L⌋₊ : ℕ)))
    (by positivity) (by positivity) ?_ ?_ ?_
  · simpa only [FiniteLaw.uniform_average, T, v, R, K, M, keep, data, Q, Qp, P, J] using htest
  · simpa only [FiniteLaw.uniform_average] using hv'
  · simpa only [FiniteLaw.probability, FiniteLaw.uniform_average, T, R, K, M, keep, data, Q, Qp, P, J] using hb
  · intro x _
    have ht := projected_padding_graph_test P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ) + (a + x.val : ℕ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp (add_right_cancel hij)))
      Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs) L K W
      (fun _ => actualPaddingDegreeCut Qp L) h
      (fun d i j => gate d i.val j.val ∧ keep ((i.val : ℤ) + (a + x.val : ℕ)) ∧
        keep ((j.val : ℤ) + (a + x.val : ℕ)))
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => actualPaddingCoefficient_nonneg q) hV f hf
    simpa only [primeBlockCompression, T, v, Fintype.card_fin] using ht

theorem eventually_fullPadding_bilinear_testing
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop, ∀ (h : ℕ) (hh : 0 < h)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply ∅ L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
      let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ f g : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let u := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + (a + x.val : ℕ)) f
        let v := paddingTestVector Qp L (fun i : Fin M => (i.val : ℤ) + (a + x.val : ℕ)) g
        ‖inner ℂ u (primeBlockCompression P M Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep
          (a + x.val : ℕ) v)‖) ≤
        4 * ((3 * R) * (2 * M * paddingTiltNormalizer Qp) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) := by
  obtain ⟨A, hA, ht⟩ := eventually_fullPadding_testing hprime hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [ht W hW] with L htest
  intro h hh hshift hL η hη hηone eligible he
  have htest := htest h hh hshift
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  intro gate hgate f g hf hg a N hN
  let site (x : Fin N) (i : Fin M) := (i.val : ℤ) + (a + x.val : ℕ)
  let T (x : Fin N) := primeBlockCompression P M Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    L K W (fun _ => actualPaddingDegreeCut Qp L) h gate keep (a + x.val : ℕ)
  apply uniformAverage_padding_bilinear Qp L site T _ ?_ f g hf hg
  intro F hF
  exact htest hL η hη hηone eligible he gate hgate F hF a N hN

end LambertDigits.Correlation.Construction

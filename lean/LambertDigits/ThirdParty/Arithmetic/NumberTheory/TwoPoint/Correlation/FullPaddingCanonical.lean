/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformTrace.ActualMatrixTrace
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualBlockTrace
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualAffineWordComparison

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

theorem eventually_fullPadding_prime_matrix_trace (hprime : ModFiveThetaInput)
    (W : ℝ) (hW : 1 ≤ W) :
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
      let B := ⌊Real.exp L⌋₊
      let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L) h keep
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix embed (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_actual_matrix_trace_uniform 101 W (by norm_num) hW,
    hprime.eventually_actual_pool_masses ∅ W hW] with L htrace hmasses
  intro h hh hshift hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := centeredPrimeBands ∅ A W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool ∅ A W J j
  have hdegree := prime_trace_degree_budget W L hW hL
  have hep := prime_trace_endpoints L hL
  have hq (q : ℕ) (hq : q ∈ Q) : q ∈ retainedPrimeDivisors Qp := (mem_filter.mp hq).1
  intro V _ _ embed hinj hdim gate
  apply htrace h hh hshift J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ ⌈Real.exp A⌉₊
    ⌊Real.exp L⌋₊ ⌊Real.exp (100 * L + 1)⌋₊ ⌊Real.exp (2 * L)⌋₊ data hB P Q hP
    hmasses.1 hdegree.1
    (fun j => (hmasses.2.1 j).1) (fun j => (hmasses.2.1 j).2.1)
    (fun j => (hmasses.2.1 j).2.2)
    hmasses.2.2.1 hmasses.2.2.2.2.1 hmasses.2.2.2.2.2 hdegree.2
    (centeredPrimeBands_prime ∅ A W J) (centeredPrimeBands_disjoint ∅ A W J hA.le (by linarith))
    (fun _ hp => centeredPrimePool_lower_nat ∅ A W L J hA.le (by linarith) hend hp)
    (fun p hp => hB p (mem_union_left _ hp))
    hep.1 hep.2.1 hep.2.2.1 hep.2.2.2.1 hep.2.2.2.2
    (fun dq hdq => fullPaddingPrimeFamily_padding_upper h J ⌊100 * Real.log L⌋₊
      A W L η eligible hA.le (by linarith) hexclude hη hηone he hdq)
    (fun w j => centeredPrimeTuple_complement_upper ∅ A W L J hA hW hend w j)
    (fun q hqQ => retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (hq q hqQ))
    (fun q hqQ => retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (hq q hqQ))
    actualPaddingCoefficient (actualPaddingVertex Qp) (Real.exp (4 * J))
    (fun d q => (d, q) ∈ data.pairs) (fun _ => actualPaddingDegreeCut Qp L)
    actualPaddingCoefficient_nonneg (fun _ => le_rfl)
    (fun n => by rw [actualPaddingVertex_sq]; exact actualPaddingWeight_one_le Qp n)
    (Real.one_le_exp (by positivity))
    (actualPaddingVertex_residue_congr Qp)
    (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
    V embed hinj hdim gate (fun _ _ hp => hp)

theorem eventually_fullPadding_block_trace (hprime : ModFiveThetaInput)
    (W : ℝ) (hW : 1 ≤ W) :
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
      let B := ⌊Real.exp L⌋₊
      let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
      let g := actualPaddingVertex Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L) h keep
      let N := ⌈Real.exp (103 * L)⌉₊
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => matrixFrobeniusSq
        (shiftMatrix (primeBlockEmbedding (P := P) N)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [eventually_fullPadding_prime_matrix_trace hprime W hW] with L htrace
  intro h hh hshift hL η hη hηone eligible he
  dsimp only
  intro gate
  exact htrace h hh hshift hL η hη hηone eligible he _ (primeBlockEmbedding _)
    (primeBlockEmbedding_injective _) (actual_prime_block_dimension ∅ W L hW hL) gate

theorem eventually_fullPadding_word_comparison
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
      let B := ⌊Real.exp L⌋₊
      let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.eventually_actual_affine_word_comparison
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hcompare, hprime.eventually_actual_pool_masses ∅ W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro h hh hshift hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands ∅ (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply ∅ L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := fullPadding_canonical_local_exclusion h W L hh hL hW hshift
  let data := fullPaddingTraceFamily h W L eligible hL hW hexclude
  let hB := fullPaddingTraceFamily_residue_bound h W L eligible hL hW hexclude
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hmasses.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hdegree := prime_trace_degree_budget W L hW hL
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hJM : ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ 2 :=
    hdegree.1.trans (by nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hkpos : 0 < ⌊L⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr
    simpa using hL
  have hRL : ((2 * ⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hJ : (J : ℝ) ≤ L / 2 := by
    have hc := primeSupplyCount_mul_bound W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hc
    have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hRJ : ((2 * ⌊L⌋₊ * J : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ (Nat.cast_nonneg J) (by linarith : 0 ≤ L)]
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    fullPaddingPrimeFamily_pairs_card h J ⌊100 * Real.log L⌋₊
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) hexclude hL hη hηone he
  intro w forward padding hclosed a N hN
  have hq : Q ⊆ retainedPrimeDivisors data.Q := fun q hq => (mem_filter.mp hq).1
  simpa only [data, fullPaddingTraceFamily, fullPaddingPrimeFamily, Q, Qp, J,
    Nat.cast_one, one_mul] using hcompare h J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (centeredPrimeBands_prime ∅ _ W J)
    (centeredPrimeBands_disjoint ∅ _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (actualColumnLabel data (fun j => centeredPrimeBand_subset_pool ∅ _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) a 1 N
    (fullPaddingTraceFamily_origin_one h W L eligible hL hW hexclude) hN

end LambertDigits.Correlation.Construction

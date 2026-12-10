/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.MaskedAffineComparison
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexIntegerOrigins

/-! # The uniform signed-word comparison for exact supplies and full padding masks
-/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), the Braverman exponent precedes the column mass and all shifts. -/
theorem eventually_paper_word_comparison (hBr : BravermanDepth22Input) :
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
      let B := ⌊Real.exp L⌋₊
      let hB := paperTraceFamily_residue_bound h W L eligible hL hW hexclude
      ∀ mask : ℕ → (Qp → Bool) → Prop,
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (paddingMaskExtra Qp L mask) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct h weight (a + l * x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := eventually_masked_affine_word_comparison hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [hcompare, eventually_paperPrimePoolMasses W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro h hh hshift l hl hlsmall hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let Qp := truncatedPaddingSupply L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let hexclude := paperPrimeCanonicalExclusion h W L hh hL hW hshift
  let data := paperTraceFamily h W L eligible hL hW hexclude
  let hB := paperTraceFamily_residue_bound h W L eligible hL hW hexclude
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
    paperPrimeFamily_pairs_card h J ⌊100 * Real.log L⌋₊
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) hexclude hL hη hηone he
  intro mask w forward padding hclosed a N hN
  have hq : Q ⊆ retainedPrimeDivisors data.Q := fun q hq => (mem_filter.mp hq).1
  simpa only [data, paperTraceFamily, paperPrimeFamily, Q, Qp, J,
    Nat.cast_one, one_mul] using hcompare h J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (paperCenteredPrimeBands_prime _ W J)
    (paperCenteredPrimeBands_disjoint _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (actualColumnLabel data (fun j => paperCenteredPrimeBand_subset_pool _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) mask a l N
    (paperTraceFamily_coprime h W L eligible hL hW hexclude l hl hlsmall) hN

/-- Paper: as:graph (Lemma E.9), a full-state padding mask depends only on the padding residues. -/
theorem paddingMaskExtra_residue_congr (Qp : Finset ℕ) (L : ℝ)
    (mask : ℕ → (Qp → Bool) → Prop) (d : ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    paddingMaskExtra Qp L mask d n ↔ paddingMaskExtra Qp L mask d m := by
  have hb : (fun p : Qp => decide ((p.val : ℤ) ∣ n)) =
      (fun p : Qp => decide ((p.val : ℤ) ∣ m)) := by
    funext p
    apply decide_eq_decide.mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p p.property]
  unfold paddingMaskExtra
  rw [actualPaddingDegreeCut_residue_congr Qp L n m hnm, hb]

#check @paddingMaskExtra_residue_congr
#print axioms paddingMaskExtra_residue_congr

#check @eventually_paper_word_comparison
#print axioms eventually_paper_word_comparison
end LambertDigits.Correlation.Construction.ComplexGraph

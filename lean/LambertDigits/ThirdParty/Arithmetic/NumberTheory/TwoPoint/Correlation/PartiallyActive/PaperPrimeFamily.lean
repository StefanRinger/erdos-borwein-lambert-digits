/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeTraceParameters
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimePairCatalog

/-! Adapted from `Correlation/FullPaddingFamily.lean` (OpenAI, Apache-2.0).
Both the column endpoint convention and the padding pool are now the
literal supplies of the graph lemma.
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:graph (Lemma E.9), the two actual prime pools are disjoint. -/
theorem paperPrimePools_disjoint (A W L : ℝ) (J : ℕ) :
    Disjoint (paperCenteredPrimePool A W J) (truncatedPaddingSupply L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := mem_primeTuplePool.mp hp
  have hmod := (paperCenteredPrimeSupply_mem.mp hj).2.1
  have hnot := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hq).1).1).2.2
  exact hnot hmod

/-- Paper: as:graph (Lemma E.9), the actual finite prohibited-word data. -/
noncomputable def paperPrimeFamily (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool A W J, ¬p ∣ h) :
    ProhibitedPrimeFamily h J M where
  P := paperCenteredPrimePool A W J
  Q := truncatedPaddingSupply L
  pairs := primeFamilyPairs (paperCenteredPrimeBands A W J) (truncatedPaddingSupply L) M eligible
  primeP p hp := primeTuplePool_prime (paperCenteredPrimeBands_prime A W J) hp
  primeQ _ hp := truncatedPaddingSupply_prime hp
  disjoint := paperPrimePools_disjoint A W L J
  excluded := hP
  tuple_squarefree dq hdq :=
    (primeTupleDivisors_arithmetic _ (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).1
  padding_squarefree dq hdq :=
    retainedPrimeDivisor_squarefree _ (fun _ hp => truncatedPaddingSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1
  tuple_card dq hdq :=
    (primeTupleDivisors_arithmetic _ (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.1
  padding_card dq hdq := (mem_primeFamilyPairs.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (primeTupleDivisors_arithmetic _ (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.2
  padding_pool dq hdq :=
    retainedPrimeDivisor_factors _ (fun _ hp => truncatedPaddingSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1

/-- Paper: as:graph (Lemma E.9), the numerical pair catalogue has no implicit exclusions. -/
theorem paperPrimeFamily_pairs (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool A W J, ¬p ∣ h) (d q : ℕ) :
    (d, q) ∈ (paperPrimeFamily h J M A W L eligible hA hW hP).pairs ↔
      d ∈ primeTupleDivisors (paperCenteredPrimeBands A W J) ∧
        q ∈ retainedPrimeDivisors (truncatedPaddingSupply L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := mem_primeFamilyPairs

/-- Paper: as:graph (Lemma E.9), all selected moduli lie below the exact common upper bound. -/
theorem paperPrimeFamily_residue_bound (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool A W J, ¬p ∣ h)
    (hend : primeSupplyEndpoint A W J ≤ L) {p : ℕ}
    (hp : p ∈ (paperPrimeFamily h J M A W L eligible hA hW hP).P ∪
      (paperPrimeFamily h J M A W L eligible hA hW hP).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (paperCenteredPrimePool_bounds A W L J hA hW hend hp).2.le
  · exact truncatedPaddingSupply_upper hp

/-- Paper: as:graph (Lemma E.9), the padding upper bound follows from the actual bin. -/
theorem paperPrimeFamily_padding_upper (h J M : ℕ) (A W L η : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool A W J, ¬p ∣ h)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q)
    {dq : ℕ × ℕ}
    (hdq : dq ∈ (paperPrimeFamily h J M A W L eligible hA hW hP).pairs) :
    dq.2 ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  have hm := (paperPrimeFamily_pairs h J M A W L eligible hA hW hP dq.1 dq.2).mp hdq
  have hs := (paperPrimeFamily h J M A W L eligible hA hW hP).tuple_squarefree dq hdq
  exact paddingPairEligible_padding_upper hη hηone (Nat.pos_of_ne_zero hs.ne_zero)
    (he dq.1 dq.2 hm.2.2.2)

/-- Paper: as:graph (Lemma E.9), the finite catalogue size is exponentially bounded. -/
theorem paperPrimeFamily_pairs_card (h J M : ℕ) (A W L η : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool A W J, ¬p ∣ h) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q) :
    ((paperPrimeFamily h J M A W L eligible hA hW hP).pairs.card : ℝ) ≤
      Real.exp (101 * L) := by
  let data := paperPrimeFamily h J M A W L eligible hA hW hP
  have hb : data.pairs.card ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply data.pairs_card_le
    intro dq hdq
    have hm := (paperPrimeFamily_pairs h J M A W L eligible hA hW hP dq.1 dq.2).mp hdq
    exact paddingPairEligible_product_upper hη hηone (he _ _ hm.2.2.2)
  exact (show (data.pairs.card : ℝ) ≤ (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) by exact_mod_cast hb).trans
    ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by linarith)))

/-- Paper: as:graph (Lemma E.9), canonical scales with the exact prime supplies.
-/
noncomputable def paperTraceFamily (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    ProhibitedPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊ :=
  paperPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hP

/-- Paper: as:graph (Lemma E.9), canonical residue bound for the actual data. -/
theorem paperTraceFamily_residue_bound (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    ∀ p ∈ (paperTraceFamily h W L eligible hL hW hP).P ∪
      (paperTraceFamily h W L eligible hL hW hP).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => paperPrimeFamily_residue_bound h _ _ _ W L eligible _ _ hP
    (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hp

/-- Paper: as:graph (Lemma E.9), uniform coprimality with every allowed progression modulus. -/
theorem paperTraceFamily_coprime (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h)
    (l : ℕ) (hl : 0 < l) (hsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    ∀ p ∈ (paperTraceFamily h W L eligible hL hW hP).P ∪
      (paperTraceFamily h W L eligible hL hW hP).Q, l.Coprime p := by
  intro p hp
  have hprime := (paperTraceFamily h W L eligible hL hW hP).prime ⟨p, hp⟩
  apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
  rcases mem_union.mp hp with hp | hp
  · exact paperPrimeCanonicalExclusion l W L hl hL hW hsmall p hp
  · intro hpl
    have hple : (p : ℝ) ≤ l := by exact_mod_cast Nat.le_of_dvd hl hpl
    have hlL : (l : ℝ) ≤ L := hsmall.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (show (1 / 100 : ℝ) ≤ 1 by norm_num))
    exact (not_lt_of_ge (hple.trans hlL)) (truncatedPaddingSupply_lower (zero_le_one.trans hL) hp)

#print axioms paperPrimePools_disjoint
#print axioms paperPrimeFamily_pairs
#print axioms paperPrimeFamily_residue_bound
#print axioms paperPrimeFamily_padding_upper
#print axioms paperPrimeFamily_pairs_card
#print axioms paperTraceFamily_residue_bound
#print axioms paperTraceFamily_coprime

end LambertDigits.Correlation.Construction

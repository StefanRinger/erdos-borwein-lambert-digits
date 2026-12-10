/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeTraceParameters
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimePairCatalog
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingTilt

/-! The internal padding supply is kept full. Only primes in the centered
pool must avoid the shift. Numerical eligibility may select divisors
from a smaller padding supply after the uncut graph estimate.

No uniform graph conclusion is asserted here.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

/-- Full internal padding and the precise local exclusion condition needed
by `ProhibitedPrimeFamily`; no exclusion condition on its `Q` field. -/
noncomputable def fullPaddingPrimeFamily (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h) :
    ProhibitedPrimeFamily h J M where
  P := centeredPrimePool ∅ A W J
  Q := paddingPrimeSupply ∅ L
  pairs := primeFamilyPairs (centeredPrimeBands ∅ A W J)
    (paddingPrimeSupply ∅ L) M eligible
  primeP p hp := primeTuplePool_prime (centeredPrimeBands_prime ∅ A W J) hp
  primeQ _ hp := paddingPrimeSupply_prime hp
  disjoint := centeredPrimePool_disjoint_padding ∅ A W L J
  excluded := hP
  tuple_squarefree dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime ∅ A W J)
      (centeredPrimeBands_disjoint ∅ A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).1
  padding_squarefree dq hdq :=
    retainedPrimeDivisor_squarefree _ (fun _ hp => paddingPrimeSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1
  tuple_card dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime ∅ A W J)
      (centeredPrimeBands_disjoint ∅ A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.1
  padding_card dq hdq := (mem_primeFamilyPairs.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (primeTupleDivisors_arithmetic _ (centeredPrimeBands_prime ∅ A W J)
      (centeredPrimeBands_disjoint ∅ A W J hA hW) (mem_primeFamilyPairs.mp hdq).1).2.2
  padding_pool dq hdq :=
    retainedPrimeDivisor_factors _ (fun _ hp => paddingPrimeSupply_prime hp)
      (mem_primeFamilyPairs.mp hdq).2.1

lemma fullPaddingPrimeFamily_pairs (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h) (d q : ℕ) :
    (d, q) ∈ (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).pairs ↔
      d ∈ primeTupleDivisors (centeredPrimeBands ∅ A W J) ∧
        q ∈ retainedPrimeDivisors (paddingPrimeSupply ∅ L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := mem_primeFamilyPairs

lemma fullPaddingPrimeFamily_band_subset (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h) (j : Fin J) :
    centeredPrimeBands ∅ A W J j ⊆
      (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).P :=
  centeredPrimeBand_subset_pool ∅ A W J j

lemma fullPaddingPrimeFamily_residue_bound (h J M : ℕ) (A W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h)
    (hend : primeSupplyEndpoint A W J ≤ L) {p : ℕ}
    (hp : p ∈ (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).P ∪
      (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (centeredPrimePool_bounds ∅ A W L J hA hW hend hp).2
  · exact paddingPrimeSupply_bounds ∅ L hp

/-- Positivity of the shift is needed: every prime divides zero. -/
lemma fullPadding_local_exclusion (h J : ℕ) (A W L : ℝ)
    (hh : 0 < h) (hsmall : (h : ℝ) ≤ Real.exp A)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L) :
    ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h := by
  intro p hp hph
  have hp_le : (p : ℝ) ≤ h := by exact_mod_cast Nat.le_of_dvd hh hph
  exact (not_lt_of_ge (hp_le.trans hsmall))
    (centeredPrimePool_bounds ∅ A W L J hA hW hend hp).1

lemma fullPadding_canonical_local_exclusion (h : ℕ) (W L : ℝ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hsmall : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h := by
  apply fullPadding_local_exclusion h (primeSupplyCount W L)
    (L ^ (199 / 200 : ℝ)) W L hh
  · have hexp : L ^ (199 / 200 : ℝ) ≤ Real.exp (L ^ (199 / 200 : ℝ)) := by
      linarith [Real.add_one_le_exp (L ^ (199 / 200 : ℝ))]
    exact (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hL
      (show (1 / 100 : ℝ) ≤ 199 / 200 by norm_num))).trans hexp
  · exact Real.rpow_nonneg (zero_le_one.trans hL) _
  · exact zero_le_one.trans hW
  · exact primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL

lemma fullPaddingPrimeFamily_padding_upper (h J M : ℕ) (A W L η : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q)
    {dq : ℕ × ℕ}
    (hdq : dq ∈ (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).pairs) :
    dq.2 ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  have hm := (fullPaddingPrimeFamily_pairs h J M A W L eligible hA hW hP
    dq.1 dq.2).mp hdq
  have hs := (fullPaddingPrimeFamily h J M A W L eligible hA hW hP).tuple_squarefree dq hdq
  exact paddingPairEligible_padding_upper hη hηone (Nat.pos_of_ne_zero hs.ne_zero)
    (he dq.1 dq.2 hm.2.2.2)

lemma fullPaddingPrimeFamily_pairs_card (h J M : ℕ) (A W L η : ℝ)
    (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ A W J, ¬p ∣ h) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → PaddingPairEligible L η d q) :
    ((fullPaddingPrimeFamily h J M A W L eligible hA hW hP).pairs.card : ℝ) ≤
      Real.exp (101 * L) := by
  let data := fullPaddingPrimeFamily h J M A W L eligible hA hW hP
  have hb : data.pairs.card ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply data.pairs_card_le
    intro dq hdq
    have hm := (fullPaddingPrimeFamily_pairs h J M A W L eligible hA hW hP
      dq.1 dq.2).mp hdq
    exact paddingPairEligible_product_upper hη hηone (he _ _ hm.2.2.2)
  have hbr : (data.pairs.card : ℝ) ≤ (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) :=
    Nat.cast_le.mpr hb
  exact (hbr.trans (Nat.floor_le (Real.exp_pos _).le)).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- The canonical scales, with local shift coprimality kept as an explicit
finite premise. This definition contains no asymptotic assertion. -/
noncomputable def fullPaddingTraceFamily (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    ProhibitedPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊ :=
  fullPaddingPrimeFamily h (primeSupplyCount W L) ⌊100 * Real.log L⌋₊
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hP

lemma fullPaddingTraceFamily_residue_bound (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    ∀ p ∈ (fullPaddingTraceFamily h W L eligible hL hW hP).P ∪
      (fullPaddingTraceFamily h W L eligible hL hW hP).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => fullPaddingPrimeFamily_residue_bound h _ _ _ W L eligible _ _ hP
    (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hp

/-- The internal origin modulus can remain one even when the final
correlation is masked by a progression after graph closure. -/
lemma fullPaddingTraceFamily_origin_one (h : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hP : ∀ p ∈ centeredPrimePool ∅ (L ^ (199 / 200 : ℝ)) W
      (primeSupplyCount W L), ¬p ∣ h) :
    ∀ p ∈ (fullPaddingTraceFamily h W L eligible hL hW hP).P ∪
      (fullPaddingTraceFamily h W L eligible hL hW hP).Q, Nat.Coprime 1 p :=
  fun _ _ => by simp

/-- Restriction can be imposed on the pair catalog without changing the
internal prime supply of the residue model. -/
lemma fullPadding_retained_filter (Qsmall Qfull : Finset ℕ)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime) :
    (retainedPrimeDivisors Qfull).filter (fun q => q.primeFactors ⊆ Qsmall) =
      retainedPrimeDivisors Qsmall := by
  ext q
  constructor
  · intro hq
    obtain ⟨U, hU, rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    have hUfull : U ⊆ Qfull := mem_powerset.mp hU
    have hUsmall := (mem_filter.mp hq).2
    rw [Nat.primeFactors_prod (fun p hp => hprime p (hUfull hp))] at hUsmall
    exact mem_image.mpr ⟨U, mem_powerset.mpr hUsmall, rfl⟩
  · intro hq
    have hfac := retainedPrimeDivisor_factors Qsmall (fun p hp => hprime p (hQ hp)) hq
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨U, mem_powerset.mpr ((mem_powerset.mp hU).trans hQ), rfl⟩, hfac⟩

lemma fullPadding_retained_iff (Qsmall Qfull : Finset ℕ)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime) (q : ℕ) :
    q ∈ retainedPrimeDivisors Qsmall ↔
      q ∈ retainedPrimeDivisors Qfull ∧ q.primeFactors ⊆ Qsmall := by
  rw [← fullPadding_retained_filter Qsmall Qfull hQ hprime, mem_filter]

lemma fullPadding_pair_catalog {J : ℕ} (P : Fin J → Finset ℕ)
    (Qsmall Qfull : Finset ℕ) (M : ℕ) (eligible : ℕ → ℕ → Prop)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime) :
    primeFamilyPairs P Qfull M (fun d q => eligible d q ∧ q.primeFactors ⊆ Qsmall) =
      primeFamilyPairs P Qsmall M eligible := by
  ext dq
  simp only [mem_primeFamilyPairs,
    fullPadding_retained_iff Qsmall Qfull hQ hprime dq.2]
  tauto

/-- Exact finite cost of keeping a larger internal padding supply. -/
lemma fullPadding_normalizer_factor (Qsmall Qfull : Finset ℕ) (hQ : Qsmall ⊆ Qfull) :
    paddingTiltNormalizer (Qfull \ Qsmall) * paddingTiltNormalizer Qsmall =
      paddingTiltNormalizer Qfull := by
  unfold paddingTiltNormalizer
  rw [Finset.prod_coe_sort (Qfull \ Qsmall) (fun p : ℕ => 1 + 4 / (p : ℝ)),
    Finset.prod_coe_sort Qsmall (fun p : ℕ => 1 + 4 / (p : ℝ)),
    Finset.prod_coe_sort Qfull (fun p : ℕ => 1 + 4 / (p : ℝ))]
  exact Finset.prod_sdiff hQ

lemma fullPadding_normalizer_ratio (Qsmall Qfull : Finset ℕ) (hQ : Qsmall ⊆ Qfull) :
    paddingTiltNormalizer Qfull / paddingTiltNormalizer Qsmall =
      paddingTiltNormalizer (Qfull \ Qsmall) := by
  exact ((eq_div_iff (paddingTiltNormalizer_pos Qsmall).ne').mpr
    (fullPadding_normalizer_factor Qsmall Qfull hQ)).symm

/-- Apply with the standard upper and retained-mass lower bounds.
Only the normalizers change, and the common tuple mass cancels. -/
lemma fullPadding_mass_ratio (Qsmall Qfull : Finset ℕ) (hQ : Qsmall ⊆ Qfull)
    (V Ssmall Sfull : ℝ) (hV : 0 < V)
    (hsmall : paddingTiltNormalizer Qsmall * V / 2 ≤ Ssmall)
    (hfull : Sfull ≤ paddingTiltNormalizer Qfull * V) :
    Sfull / Ssmall ≤ 2 * paddingTiltNormalizer (Qfull \ Qsmall) := by
  have hsmall_pos : 0 < Ssmall :=
    (half_pos (mul_pos (paddingTiltNormalizer_pos Qsmall) hV)).trans_le hsmall
  apply (div_le_iff₀ hsmall_pos).mpr
  have hmul := mul_le_mul_of_nonneg_left hsmall
    (paddingTiltNormalizer_pos (Qfull \ Qsmall)).le
  have hid := congrArg (fun x : ℝ => x * V)
    (fullPadding_normalizer_factor Qsmall Qfull hQ)
  nlinarith

end LambertDigits.Correlation.Construction

/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfMismatch
import LambertDigits.Arithmetic.Model.Mertens

/-! Exact finite cutoff comparison for the attained real-character minimum. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter Finset
open scoped Classical BigOperators Topology
noncomputable section

/-- Paper: eq:half-mismatch (Equation E.8), changing the lower cutoff
    removes at most the full reciprocal-prime mass between the cutoffs. -/
theorem halfMismatchSum_cutoff_compare (P₀ : Set ℕ) {A A' X : ℝ}
    (hlam : 1 ≤ lam X) (hAA : A ≤ A') {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ halfMismatchSum P₀ A X χ - halfMismatchSum P₀ A' X χ ∧
    halfMismatchSum P₀ A X χ - halfMismatchSum P₀ A' X χ ≤
      LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A') := by
  let P := fun t : ℝ => (range (⌊halfMismatchUpper X⌋₊+1)).filter
    (fun p : ℕ => p.Prime ∧ (lam X)^t < (p : ℝ) ∧
      ((p ∈ P₀ ∧ χ (p : ZMod q) ≠ -1) ∨ (p ∉ P₀ ∧ χ (p : ZMod q) = -1)))
  have hcut : (lam X)^A ≤ (lam X)^A' := Real.rpow_le_rpow_of_exponent_le hlam hAA
  have hsub : P A' ⊆ P A := by
    intro p hp
    obtain ⟨hp0,hprime,hlo,hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp0,hprime,hcut.trans_lt hlo,hm⟩
  have heq : halfMismatchSum P₀ A X χ - halfMismatchSum P₀ A' X χ =
      ∑ p ∈ P A \ P A', (1 : ℝ)/p := (sum_sdiff_eq_sub hsub).symm
  rw [heq]
  constructor
  · exact sum_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
  · have hsmall : P A \ P A' ⊆ ((⌊(lam X)^A'⌋₊).primesLE.filter
        (fun p : ℕ => (lam X)^A < (p : ℝ))) := by
      intro p hp
      obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
      obtain ⟨hp0,hprime,hlo,hm⟩ := mem_filter.mp hp
      have hhi : (p : ℝ) ≤ (lam X)^A' := le_of_not_gt (fun h =>
        hnot (mem_filter.mpr ⟨hp0,hprime,h,hm⟩))
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hprime⟩,hlo⟩
      exact (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mpr hhi
    unfold LambertDigits.Arithmetic.Model.primeWindow
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg hsmall
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: eq:half-mismatch (Equation E.8), the same cutoff estimate
    holds for the actual minimum over all real characters. -/
theorem halfMismatch_cutoff_compare (P₀ : Set ℕ) {A A' X : ℝ}
    (hlam : 1 ≤ lam X) (hAA : A ≤ A')
    (hQ : 1 ≤ Real.log X ^ (1 / 125 : ℝ)) :
    0 ≤ halfMismatch P₀ A X - halfMismatch P₀ A' X ∧
    halfMismatch P₀ A X - halfMismatch P₀ A' X ≤
      LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A') := by
  obtain ⟨q,hq,hqQ,χ,hχ,hχeq⟩ := halfMismatch_attained P₀ A X hQ
  have hm := halfMismatch_le_sum P₀ A' X hq hqQ χ hχ
  have hcomp := (halfMismatchSum_cutoff_compare P₀ hlam hAA χ).1
  constructor
  · linarith
  · obtain ⟨q',hq',hqQ',χ',hχ',hχeq'⟩ := halfMismatch_attained P₀ A' X hQ
    have hm' := halfMismatch_le_sum P₀ A X hq' hqQ' χ' hχ'
    have hcomp' := (halfMismatchSum_cutoff_compare P₀ hlam hAA χ').2
    linarith

#print axioms halfMismatchSum_cutoff_compare
#print axioms halfMismatch_cutoff_compare
end
end LambertDigits.Correlation.Construction

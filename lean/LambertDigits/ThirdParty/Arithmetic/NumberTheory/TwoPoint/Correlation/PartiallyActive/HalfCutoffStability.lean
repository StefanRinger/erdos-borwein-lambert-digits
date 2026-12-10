/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoffComparison

/-! Uniform o(1) cutoff stability for the real-character mismatch. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter
open scoped Classical Topology
noncomputable section

/-- Paper: eq:half-mismatch (Equation E.8), the full cutoff-window
    mass tends to the literal logarithmic ratio of exponents. -/
theorem halfCutoffWindow_tendsto {A A' : ℝ} (hA : 1 ≤ A) (hA' : 1 ≤ A')
    (hAA : A ≤ A') :
    Tendsto (fun X : ℝ => LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A'))
      atTop (𝓝 (Real.log (A'/A))) := by
  have hA0 : 0 < A := by linarith
  have hA'0 : 0 < A' := by linarith
  have hL : Tendsto lam atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlow := (tendsto_rpow_atTop hA0).comp hL
  have hhigh := (tendsto_rpow_atTop hA'0).comp hL
  have horder : ∀ᶠ X : ℝ in atTop, (lam X)^A ≤ (lam X)^A' := by
    filter_upwards [hL.eventually_ge_atTop 1] with X hlam
    exact Real.rpow_le_rpow_of_exponent_le hlam hAA
  have hdiff := LambertDigits.Arithmetic.Model.mertens_window_tendsto
    (fun X => (lam X)^A) (fun X => (lam X)^A') hlow hhigh horder
  have hzero : Tendsto (fun X : ℝ => LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A') -
      Real.log (A'/A)) atTop (𝓝 0) := by
    apply hdiff.congr'
    filter_upwards [hL.eventually_gt_atTop 1] with X hlam
    have hlam0 : 0 < lam X := by linarith
    have hlog : 0 < Real.log (lam X) := Real.log_pos hlam
    rw [Real.log_rpow hlam0 A',Real.log_rpow hlam0 A,
      Real.log_mul hA'0.ne' hlog.ne',Real.log_mul hA0.ne' hlog.ne',
      Real.log_div hA'0.ne' hA0.ne']
    ring
  simpa only [sub_add_cancel,zero_add] using hzero.add_const (Real.log (A'/A))

/-- Paper: eq:half-mismatch (Equation E.8), ordered cutoff stability
    uniform in every active prime set. -/
theorem halfMismatch_cutoff_stability_ordered {A A' : ℝ}
    (hA : 1 ≤ A) (hA' : 1 ≤ A') (hAA : A ≤ A') :
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      (∀ X, 0 ≤ error X) ∧
      ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
        |halfMismatch P₀ A X - halfMismatch P₀ A' X| ≤
          |Real.log (A'/A)| + error X := by
  let C := Real.log (A'/A)
  let error := fun X : ℝ => |LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A') - C|
  have hC : 0 ≤ C := Real.log_nonneg ((one_le_div (show 0 < A by linarith)).mpr hAA)
  have he : Tendsto error atTop (𝓝 0) := by
    simpa only [C,error,sub_self,abs_zero] using ((halfCutoffWindow_tendsto hA hA' hAA).sub_const C).abs
  refine ⟨error,he,fun X => abs_nonneg _,?_⟩
  have hL : Tendsto lam atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hlam hlog P₀
  have hQ : 1 ≤ Real.log X ^ (1/125 : ℝ) := Real.one_le_rpow hlog (by norm_num)
  have hh := halfMismatch_cutoff_compare P₀ hlam hAA hQ
  rw [abs_of_nonneg hh.1,abs_of_nonneg hC]
  have hbound := le_abs_self (LambertDigits.Arithmetic.Model.primeWindow ((lam X)^A) ((lam X)^A') - C)
  dsimp only [error]
  linarith

/-- Paper: eq:half-mismatch (Equation E.8), the literal
    |Delta_A-Delta_A'|≤|log(A'/A)|+o(1), uniform in the active set. -/
theorem halfMismatch_cutoff_stability {A A' : ℝ} (hA : 1 ≤ A) (hA' : 1 ≤ A') :
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧
      (∀ X, 0 ≤ error X) ∧
      ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
        |halfMismatch P₀ A X - halfMismatch P₀ A' X| ≤
          |Real.log (A'/A)| + error X := by
  rcases le_total A A' with hAA | hAA
  · exact halfMismatch_cutoff_stability_ordered hA hA' hAA
  · obtain ⟨error,he,he0,hbound⟩ := halfMismatch_cutoff_stability_ordered hA' hA hAA
    refine ⟨error,he,he0,?_⟩
    have heq : |Real.log (A/A')| = |Real.log (A'/A)| := by
      rw [Real.log_div (show A ≠ 0 by linarith) (show A' ≠ 0 by linarith),
        Real.log_div (show A' ≠ 0 by linarith) (show A ≠ 0 by linarith)]
      exact abs_sub_comm _ _
    filter_upwards [hbound] with X hX P₀
    rw [abs_sub_comm (halfMismatch P₀ A X) (halfMismatch P₀ A' X),← heq]
    exact hX P₀

/-- Paper: prop:half-import (Proposition E.16(i)), a fixed change of
    prime-prescription cutoff costs only a uniform fixed constant. -/
theorem halfMismatch_cutoff_eventually_bounded {A A' : ℝ} (hA : 1 ≤ A) (hA' : 1 ≤ A') :
    ∀ᶠ X : ℝ in atTop, ∀ P₀ : Set ℕ,
      |halfMismatch P₀ A X - halfMismatch P₀ A' X| ≤ |Real.log (A'/A)| + 1 := by
  obtain ⟨error,he,he0,hbound⟩ := halfMismatch_cutoff_stability hA hA'
  filter_upwards [hbound,he.eventually_le_const (by norm_num : (0 : ℝ)<1)] with X hX herr P₀
  have hh := hX P₀
  linarith

#print axioms halfMismatch_cutoff_stability
#print axioms halfMismatch_cutoff_eventually_bounded
end
end LambertDigits.Correlation.Construction

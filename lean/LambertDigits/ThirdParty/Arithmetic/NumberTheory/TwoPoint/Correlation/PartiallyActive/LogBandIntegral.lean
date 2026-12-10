/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingPrimeOscillation

/-! Adapted from the finite logarithmic integral proofs in
`Bounds/CosineLogIntegral.lean` and `Bounds/PaddingPrimeOscillation.lean`
(OpenAI, Apache-2.0). The moving lower endpoint is essential for E.7. -/

namespace LambertDigits.Correlation.Construction

open MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:anticoncentration (Lemma E.7), finite logarithmic-band estimate. -/
theorem logarithmicOscillationBandLowerPos (T a b : ℝ)
    (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((1 + b * T) / (1 + a * T)) - 4 ≤
      ∫ y in a..b, (1 - Real.cos (T * y)) / y := by
  let A := max a T⁻¹
  have haA : a ≤ A := le_max_left _ _
  have hA : 0 < A := ha.trans_le haA
  have hb : 0 < b := ha.trans_le hab
  have hTA : 1 ≤ T * A := by
    calc
      1 = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hAT : A * T ≤ 1 + a * T := by
    by_cases hh : a ≤ T⁻¹
    · simp only [A, max_eq_right hh, inv_mul_cancel₀ hT.ne']
      nlinarith [mul_pos ha hT]
    · simp only [A, max_eq_left (le_of_not_ge hh)]
      linarith
  by_cases hbA : b < A
  · have hsmall : b * T < 1 := by
      rcases lt_max_iff.mp hbA with hh | hh
      · exact False.elim (not_lt_of_ge hab hh)
      · simpa only [inv_mul_cancel₀ hT.ne'] using mul_lt_mul_of_pos_right hh hT
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + b * T)
    have hden : 0 ≤ Real.log (1 + a * T) := Real.log_nonneg (by nlinarith [mul_pos ha hT])
    have hnonneg := logarithmic_oscillation_nonneg T a b ha hab
    rw [Real.log_div (by positivity : 1 + b * T ≠ 0)
      (by positivity : 1 + a * T ≠ 0)]
    linarith
  have hAb : A ≤ b := le_of_not_gt hbA
  have hcont (u v : ℝ) (hu : 0 < u) :
      ContinuousOn (fun y => (1 - Real.cos (T * y)) / y) (Set.Icc u v) := by
    intro y hy
    have hy0 := (hu.trans_le hy.1).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y => (1 - Real.cos (T * y)) / y) y).continuousWithinAt
  have hhead : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume a A :=
    (hcont a A ha).intervalIntegrable_of_Icc haA
  have htail : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume A b :=
    (hcont A b hA).intervalIntegrable_of_Icc hAb
  have hrestrict : (∫ y in A..b, (1 - Real.cos (T * y)) / y) ≤
      ∫ y in a..b, (1 - Real.cos (T * y)) / y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hhead htail]
    have hh := logarithmic_oscillation_nonneg T a A ha haA
    linarith
  have hi : (∫ y in A..b, (1 - Real.cos (T * y)) / y) =
      Real.log (b / A) - ∫ y in A..b, Real.cos (T * y) / y := by
    have hi₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume A b := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAb)
      intro y hy
      exact (continuousAt_const.div continuousAt_id (hA.trans_le hy.1).ne').continuousWithinAt
    have hi₂ : IntervalIntegrable (fun y : ℝ => Real.cos (T * y) / y) volume A b := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAb)
      intro y hy
      have hy0 := (hA.trans_le hy.1).ne'
      exact (by fun_prop (disch := assumption) :
        ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
    rw [← integral_one_div_of_pos hA hb, ← intervalIntegral.integral_sub hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hcos := (abs_le.mp (cosine_log_tail T A b hT hA hAb hTA)).2
  have hratio : 1 ≤ b / A := (le_div_iff₀ hA).mpr (by simpa using hAb)
  have hsize : (1 + b * T) / (1 + a * T) ≤ 2 * (b / A) := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + a * T)).mpr
    have hh := mul_le_mul_of_nonneg_right hAT (div_nonneg hb.le hA.le)
    have he : (A * T) * (b / A) = b * T := by field_simp
    rw [he] at hh
    have hu : 1 ≤ (1 + a * T) * (b / A) := by
      nlinarith [mul_pos ha hT]
    nlinarith
  have hlog : Real.log ((1 + b * T) / (1 + a * T)) ≤ Real.log (b / A) + 1 := by
    have hh := Real.log_le_log (by positivity : 0 < (1 + b * T) / (1 + a * T)) hsize
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hb hA).ne'] at hh
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [hi] at hrestrict
  linarith

/-- Paper: as:anticoncentration (Lemma E.7), uniform in the frequency. -/
theorem logarithmicOscillationBandLower (t a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((1 + b * |t|) / (1 + a * |t|)) - 4 ≤
      ∫ y in a..b, (1 - Real.cos (t * y)) / y := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have hh := logarithmicOscillationBandLowerPos |t| a b (abs_pos.mpr ht0) ha hab
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with ht' | ht'
    · rw [abs_of_nonneg ht']
    · rw [abs_of_neg ht', neg_mul, Real.cos_neg]
  simpa only [hcos] using hh

/-- Paper: as:anticoncentration (Lemma E.7), logarithmic change of variables. -/
theorem oscillatoryLogSubstitutionBand (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Real.exp a..Real.exp b, oscillatoryReciprocalLog t x) =
      ∫ y in a..b, (1 - Real.cos (t * y)) / y := by
  have hexp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hxn (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp a) (Real.exp b)) : 0 < x := by
    have hx' : x ∈ Set.Icc (Real.exp a) (Real.exp b) := by
      simpa only [Set.uIcc_of_le hexp] using hx
    exact (Real.exp_pos a).trans_le hx'.1
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp a) (Real.exp b)) :
      HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (hxn x hx).ne'
  have hdcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (Real.exp a) (Real.exp b)) :=
    continuousOn_id.inv₀ (fun x hx => (hxn x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc (Real.exp a) (Real.exp b)) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.Icc (Real.exp a) (Real.exp b) := by
      simpa only [Set.uIcc_of_le hexp] using hx
    have hl : a ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos a) hx'.1
    have hn : Real.log x ≠ 0 := (ha.trans_le hl).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  have hh := intervalIntegral.integral_comp_mul_deriv' hderiv hdcont hg
  rw [Real.log_exp, Real.log_exp] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro x _
  unfold oscillatoryReciprocalLog reciprocalLog
  simp only [Function.comp_def, div_eq_mul_inv]
  ring

#print axioms logarithmicOscillationBandLowerPos
#print axioms logarithmicOscillationBandLower
#print axioms oscillatoryLogSubstitutionBand

end LambertDigits.Correlation.Construction

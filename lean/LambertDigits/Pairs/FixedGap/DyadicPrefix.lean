import LambertDigits.Pairs.FixedGap.DyadicPrefixWeights

/-! # The general fixed-gap dyadic-to-prefix transfer through every real scale -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the prefix count uses exactly the positive integers up to the real floor. -/
theorem prefixCountEqIoc (P : ℕ → Prop) (x : ℝ) :
    LambertDigits.Arithmetic.Model.prefixCount P x = ((Ioc 0 ⌊x⌋₊).filter P).card := by
  unfold LambertDigits.Arithmetic.Model.prefixCount
  congr 1

/-- Paper: cor:single-gap (Corollary 4.7), every real-scale dyadic limit with the actual slow normalization gives the corresponding prefix limit. -/
theorem weightedPrefixLimit (P : ℕ → Prop) (κ : ℝ)
    (h : Tendsto (fun u : ℝ => prefixWeight u*((LambertDigits.Arithmetic.Model.dyadicCount P u : ℝ)/u))
      atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x) atTop (𝓝 κ) := by
  let f : ℝ → ℝ := fun x => prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ
  have hlocal : ∀ R : ℝ, 2 ≤ R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, 2 ≤ x → x ≤ R → |f x| ≤ M := by
    intro R hR
    refine ⟨prefixWeight R+|κ|, add_nonneg (prefixWeightNonneg R) (abs_nonneg κ), ?_⟩
    intro x hx hxR
    have hb := LambertDigits.Correlation.Natural.natFrequencyReal_bounds P (by linarith : 0 < x)
    have hp : 0 ≤ prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x :=
      mul_nonneg (prefixWeightNonneg x) hb.1
    have hbound : prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x ≤ prefixWeight R := by
      calc
        _ ≤ prefixWeight x*1 := mul_le_mul_of_nonneg_left hb.2 (prefixWeightNonneg x)
        _ = prefixWeight x := mul_one _
        _ ≤ prefixWeight R := prefixWeightMono (by linarith) hxR
    change |prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ| ≤ _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp]; linarith)
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have herror : Tendsto (fun x : ℝ =>
      (prefixWeight x-prefixWeight (x/2))*LambertDigits.Correlation.Natural.natFrequencyReal P (x/2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 prefixWeightHalfDifferenceTendsto) ε hε,
      eventually_gt_atTop (0 : ℝ)] with x he hx
    have hb := LambertDigits.Correlation.Natural.natFrequencyReal_bounds P (by linarith : 0 < x/2)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hb.1]
    calc
      _ ≤ |prefixWeight x-prefixWeight (x/2)| *1 :=
        mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
      _ = |prefixWeight x-prefixWeight (x/2)| := mul_one _
      _ < ε := by simpa only [Real.dist_eq, sub_zero] using he
  have hmain := (prefixWeightHalfRatioTendsto.mul (h.comp hh)).const_mul (1/2 : ℝ)
  have htotal := (hmain.add (herror.const_mul (1/2 : ℝ))).sub_const (κ/2)
  have hd0 : Tendsto (fun x : ℝ =>
      (1/2 : ℝ)*(prefixWeight x/prefixWeight (x/2)*
        (prefixWeight (x/2)*((LambertDigits.Arithmetic.Model.dyadicCount P (x/2) : ℝ)/(x/2))))+
      (1/2 : ℝ)*((prefixWeight x-prefixWeight (x/2))*LambertDigits.Correlation.Natural.natFrequencyReal P (x/2))-
      κ/2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,
      show (1/2 : ℝ)*(1*κ)+(1/2 : ℝ)*0-κ/2 = 0 by ring] using htotal
  have hd : Tendsto (fun x : ℝ => f x-(1/2 : ℝ)*f (x/2)) atTop (𝓝 0) := by
    apply hd0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (prefixWeightTendstoAtTop.comp hh).eventually_gt_atTop 0] with x hx hw
    have hinc : (LambertDigits.Arithmetic.Model.prefixCount P (x/2) : ℝ)+(LambertDigits.Arithmetic.Model.dyadicCount P (x/2) : ℝ) =
        (LambertDigits.Arithmetic.Model.prefixCount P x : ℝ) := by
      have he := LambertDigits.Arithmetic.Model.prefixCount_add_dyadicCount P (x/2) (by positivity)
      rw [show (2 : ℝ)*(x/2) = x by ring] at he
      exact_mod_cast he
    dsimp only [Function.comp_apply] at hw
    dsimp only [f, LambertDigits.Correlation.Natural.natFrequencyReal]
    rw [← hinc]
    field_simp [hx.ne', hw.ne']
    ring
  have hz := tendstoZeroOfHalfDifferenceLocallyBounded f hlocal hd
  simpa only [f, sub_add_cancel, zero_add] using hz.add_const κ

/-- Paper: cor:single-gap (Corollary 4.7), eq:single-gap (Equation 4.6), the complete literal slow dyadic-to-prefix transfer without any additional assumption. -/
theorem dyadicPrefixTransfer : DyadicPrefixTransfer := by
  intro P κ h
  have hdyadic : Tendsto (fun u : ℝ => prefixWeight u*((LambertDigits.Arithmetic.Model.dyadicCount P u : ℝ)/u))
      atTop (𝓝 κ) := by
    apply h.congr'
    exact Eventually.of_forall (fun u => by
      change (prefixWeight u/u)*_ = prefixWeight u*((LambertDigits.Arithmetic.Model.dyadicCount P u : ℝ)/u)
      simp only [LambertDigits.Arithmetic.Model.dyadicCount]
      ring)
  apply (weightedPrefixLimit P κ hdyadic).congr'
  exact Eventually.of_forall (fun x => by
    simp only [LambertDigits.Correlation.Natural.natFrequencyReal, prefixCountEqIoc, prefixWeight]
    ring)

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.prefixCountEqIoc
#print axioms LambertDigits.Pairs.FixedGap.weightedPrefixLimit
#print axioms LambertDigits.Pairs.FixedGap.dyadicPrefixTransfer

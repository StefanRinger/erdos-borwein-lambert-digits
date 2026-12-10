import LambertDigits.Pairs.FixedGap.DyadicPrefixRates

/-! # Local bounds for the actual prefix error divided by its relative rate -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the relative change of normalization is negligible compared with the required error rate. -/
theorem prefixWeightHalfRatioErrorTendsto :
    Tendsto (fun x : ℝ =>
      (prefixWeight x/prefixWeight (x/2)-1)/relativeErrorRate x) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have h := prefixWeightHalfDifferenceDivRateTendsto.div_atTop
    (prefixWeightTendstoAtTop.comp hh)
  apply h.congr'
  filter_upwards [(prefixWeightTendstoAtTop.comp hh).eventually_gt_atTop 0,
    lambdaTendstoAtTop.eventually_gt_atTop 1] with x hx hr
  dsimp only [Function.comp_apply] at hx ⊢
  field_simp [hx.ne', (relativeErrorRatePos hr).ne']

/-- Paper: cor:single-gap (Corollary 4.7), the genuinely weighted prefix error is locally bounded after division by the literal relative rate. -/
theorem weightedPrefixRateLocalBound (P : ℕ → Prop) (κ : ℝ) :
    ∀ R : ℝ, exp (exp 2) ≤ R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, exp (exp 2) ≤ x → x ≤ R →
        |(prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ)/relativeErrorRate x| ≤ M := by
  intro R hR
  have hL : 1 < exp (exp (2 : ℝ)) := one_lt_exp_iff.mpr (exp_pos _)
  have hlam {x : ℝ} (hx : exp (exp 2) ≤ x) : 2 ≤ LambertDigits.Correlation.Interface.lam x := by
    have h := log_le_log (log_pos hL) (log_le_log (exp_pos _) hx)
    simpa only [LambertDigits.Correlation.Interface.lam, log_exp] using h
  have hRLam := hlam hR
  let M := (prefixWeight R+|κ|)*(LambertDigits.Correlation.Interface.lam R)^(1/4 : ℝ)/(log 2)^2
  refine ⟨M, by
    dsimp [M]
    exact div_nonneg (mul_nonneg (add_nonneg (prefixWeightNonneg R) (abs_nonneg κ))
      (rpow_nonneg (by linarith : 0 ≤ LambertDigits.Correlation.Interface.lam R) _)) (sq_nonneg _), ?_⟩
  intro x hx hxR
  have hx1 : 1 < x := hL.trans_le hx
  have hxLam := hlam hx
  have hLam : LambertDigits.Correlation.Interface.lam x ≤ LambertDigits.Correlation.Interface.lam R :=
    log_le_log (log_pos hx1) (log_le_log (by linarith) hxR)
  have hν : log 2 ≤ log (LambertDigits.Correlation.Interface.lam x) := log_le_log (by norm_num) hxLam
  have hν0 : 0 < log 2 := log_pos (by norm_num)
  have hνx : 0 < log (LambertDigits.Correlation.Interface.lam x) := hν0.trans_le hν
  have hs : (log 2)^2 ≤ (log (LambertDigits.Correlation.Interface.lam x))^2 := by nlinarith
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ LambertDigits.Correlation.Interface.lam x) hLam
    (by norm_num : (0 : ℝ) ≤ 1/4)
  have hb := LambertDigits.Correlation.Natural.natFrequencyReal_bounds P (by linarith : 0 < x)
  have hprod : 0 ≤ prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x :=
    mul_nonneg (prefixWeightNonneg x) hb.1
  have hbound : |prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ| ≤ prefixWeight R+|κ| := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hprod]
    have hpref := prefixWeightMono hx1 hxR
    have hfreq := mul_le_mul_of_nonneg_left hb.2 (prefixWeightNonneg x)
    nlinarith
  have hr : relativeErrorRate x =
      (log (LambertDigits.Correlation.Interface.lam x))^2/(LambertDigits.Correlation.Interface.lam x)^(1/4 : ℝ) := by
    rw [relativeErrorRate, Real.rpow_neg (by linarith : 0 ≤ LambertDigits.Correlation.Interface.lam x)]
    rfl
  rw [abs_div, abs_of_pos (relativeErrorRatePos (by linarith)), hr, div_div_eq_mul_div]
  change |prefixWeight x*LambertDigits.Correlation.Natural.natFrequencyReal P x-κ| *
      (LambertDigits.Correlation.Interface.lam x)^(1/4 : ℝ)/(log (LambertDigits.Correlation.Interface.lam x))^2 ≤ M
  apply div_le_div₀
    (mul_nonneg (add_nonneg (prefixWeightNonneg R) (abs_nonneg κ))
      (rpow_nonneg (by linarith : 0 ≤ LambertDigits.Correlation.Interface.lam R) _))
    (mul_le_mul hbound hp (rpow_nonneg (by linarith : 0 ≤ LambertDigits.Correlation.Interface.lam x) _)
      (add_nonneg (prefixWeightNonneg R) (abs_nonneg κ)))
    (sq_pos_of_pos hν0) hs

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.prefixWeightHalfRatioErrorTendsto
#print axioms LambertDigits.Pairs.FixedGap.weightedPrefixRateLocalBound

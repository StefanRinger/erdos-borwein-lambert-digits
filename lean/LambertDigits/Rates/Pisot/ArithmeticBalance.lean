import LambertDigits.Rates.Pisot.ArithmeticRateScales

/-! # The literal optimized Pisot balance satisfies every finite scale test -/
noncomputable section
open Filter Real LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ}

/-- Actual scales for the corrected Pisot cutoff, gap, and good dilation. -/
theorem pisot_balance_scales_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {C θ K C₀ : ℝ} (hC : 1≤C) (hθ0 : 0<θ) (hθ1 : θ<1)
    (hK : 0<K) (hC₀ : 2≤C₀) :
    ∀ᶠ Y in atTop,
      let ν:=nu d Y
      let s:=pisotWordCutoff K ν
      let g:=pisotMixingGap C θ ν
      let V:=C₀*budgetWeight ν
      let τ:=pisotBalance ((s+g:ℕ):ℝ) V
      0<s ∧ 0<V ∧ 0<τ ∧ τ≤1/6 ∧
        2*(s+g)≤ell d Y ∧ 2*(ell d Y:ℝ)≤Y ∧ 2/τ≤Y := by
  let Cs := pisotStepConstant C θ K
  have hCs : 0<Cs := pisotStepConstant_pos hC hθ0 hθ1 hK
  have hC₀p : 0<C₀ := by linarith
  have hlim := pisotWordRate_tendsto_zero.comp (nu_tendsto d)
  have hsmall : ∀ᶠ Y in atTop,
      (Cs*C₀)^(1/3:ℝ)*pisotWordRate (nu d Y)≤1/6 := by
    simpa only [mul_zero,Function.comp_apply] using
      (hlim.const_mul ((Cs*C₀)^(1/3:ℝ))).eventually_le_const
        (by norm_num : (Cs*C₀)^(1/3:ℝ)*0<(1/6:ℝ))
  filter_upwards [hsmall,(nu_tendsto d).eventually_ge_atTop (max (exp 1) (2*Cs+1)),
    nu_rpow_le_lambda_eventually d 3,inverse_ell_le_budget_eventually d,
    wordBoundary_le_budget_eventually d,
    (budgetWeight_tendsto_zero.comp (nu_tendsto d)).eventually_le_const (by norm_num : (0:ℝ)<1/2),
    d.wordLengthNat_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with Y hsmall hn hp hi hb hw hell hY
  dsimp only
  let s:=pisotWordCutoff K (nu d Y)
  let g:=pisotMixingGap C θ (nu d Y)
  let L : ℝ := ((s+g:ℕ):ℝ)
  let V:=C₀*budgetWeight (nu d Y)
  let τ:=pisotBalance L V
  have hnE : exp 1≤nu d Y := (le_max_left _ _).trans hn
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hnE
  have hnp := activeNu_pos d (Y:ℝ)
  have hs : 0<s := (pisotWordCutoff_bounds hK hnE).1
  have hL1 : 1≤L := by
    dsimp only [L]
    exact_mod_cast (show 1≤s+g by omega)
  have hLp : 0<L := by linarith
  have hVp : 0<V := mul_pos hC₀p
    (mul_pos (rpow_pos_of_pos hnp _) (log_pos ((one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hnE)))
  have hτ : 0<τ := pisotBalance_pos hLp hVp
  have hstep : L≤Cs*log (nu d Y) := pisot_cutoff_gap_le_log hC hθ0 hθ1 hK hnE
  have hτsmall : τ≤1/6 :=
    (pisotBalance_le_rate hnE hC₀p.le hCs.le hLp.le hVp.le hstep le_rfl).trans hsmall
  have hLbound : L≤Cs*nu d Y :=
    hstep.trans (mul_le_mul_of_nonneg_left (log_le_self hnp.le) hCs.le)
  have hνlarge : 2*Cs+1≤nu d Y := (le_max_right _ _).trans hn
  have hpow : (nu d Y)^3≤lambda d Y := by simpa only [rpow_ofNat] using hp
  have hfit : 2*(s+g)≤ell d Y := by
    have hh := lambda_le_ell d Y
    have hνsq : nu d Y≤(nu d Y)^2 := by nlinarith
    have hνcube : 2*Cs*nu d Y≤(nu d Y)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hνlarge (sq_nonneg (nu d Y))]
    have he : 2*L≤(ell d Y:ℝ) := by nlinarith only [hLbound,hνcube,hpow,hh]
    dsimp only [L] at he
    exact_mod_cast he
  have hellp : (0:ℝ)<ell d Y := Nat.cast_pos.mpr hell
  have hy : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hYell : 2*(ell d Y:ℝ)≤Y := by
    have hh := (div_le_iff₀ hy).mp (hb.trans hw)
    linarith
  have hlo : 2/(ell d Y:ℝ)≤V := by
    have hh := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)
    have hh' := mul_le_mul_of_nonneg_right hC₀ (budgetWeight_nonneg hn1)
    change 2/(ell d Y:ℝ)≤_
    have hh'' : 2/(ell d Y:ℝ)≤2*budgetWeight (nu d Y) := by simpa only [mul_one_div] using hh
    exact hh''.trans hh'
  have hcube := pisotBalance_cube hLp.le hVp.le
  have hVL : V≤L*V := le_mul_of_one_le_left hVp.le hL1
  have hlower : 1/τ≤(ell d Y:ℝ) := by
    have hτ1 : τ≤1 := by linarith
    have hsq : τ^2≤τ := by nlinarith
    have hcu : τ^3≤τ := by nlinarith [mul_le_mul_of_nonneg_right hτ1 (sq_nonneg τ)]
    have hlow : 2/(ell d Y:ℝ)≤τ := by nlinarith
    have hh := (div_le_iff₀ hellp).mp hlow
    apply (div_le_iff₀ hτ).mpr
    nlinarith
  exact ⟨hs,hVp,hτ,hτsmall,hfit,hYell,by
    have hh:=mul_le_mul_of_nonneg_left hlower (by norm_num : (0:ℝ)≤2)
    simpa only [mul_one_div] using hh.trans hYell⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.pisot_balance_scales_eventually

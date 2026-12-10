import LambertDigits.Pisot.Rates.EffectiveScalars

/-! # Finite scale tests for the explicit Pisot word balance

`thm:rate-pisot`: no eventual hypothesis is used in this numerical step.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- The optimized cutoff, mixing gap and balance meet every finite test
at each natural scale beyond the literal active-mass threshold. -/
theorem pisot_balance_scales_of_mass (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {C θ K C₀ : ℝ} (hC : 1≤C) (hθ0 : 0<θ) (hθ1 : θ<1)
    (hK : 0<K) (hC₀ : 2≤C₀) (A B mass : ℝ) (Y : ℕ)
    (hmass : pisotNaturalMassThreshold d C θ K C₀ A B mass ≤ lambda d Y) :
      let ν:=nu d Y
      let s:=pisotWordCutoff K ν
      let g:=pisotMixingGap C θ ν
      let V:=C₀*budgetWeight ν
      let τ:=pisotBalance ((s+g:ℕ):ℝ) V
      0<s ∧ 0<V ∧ 0<τ ∧ τ≤1/6 ∧
        2*(s+g)≤ell d Y ∧ 2*(ell d Y:ℝ)≤Y ∧ 2/τ≤Y := by
  let Cs := pisotStepConstant C θ K
  have hCs : 0 < Cs := pisotStepConstant_pos hC hθ0 hθ1 hK
  have hC₀p : 0 < C₀ := by linarith
  have harith : arithmeticMassThreshold d 2 ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hν := nu_ge_pisotWordThreshold d C θ K C₀ A B mass Y hmass
  have hνE : exp 1 ≤ nu d Y := (le_max_left _ _).trans hν
  have hνstep : 2 * Cs + 1 ≤ nu d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hn : max (exp 1) (2 * Cs + 1) ≤ nu d Y := max_le hνE hνstep
  have hsmall : Cs * C₀ * (log (nu d Y) * budgetWeight (nu d Y)) ≤ (1 / 216 : ℝ) := by
    apply log_budget_small_at hCs.le hC₀p.le
    exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hν)))
  have hp := nu_cube_le_lambda_of_mass d Y harith
  have hi := inverse_ell_le_budget_at d Y hνE
  have hb := wordBoundary_le_budget_of_mass d 2 Y harith
  have hw : budgetWeight (nu d Y) ≤ (1 / 2 : ℝ) :=
    (weighted_budget_le_half_at ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hν))))).1
  have hell : 0 < ell d Y := by have := word_length_ge_two d Y; omega
  have hY : 0 < Y := by
    have := (lambda_large_scale d Y (mass_ge_4096 d 2 Y harith)).1
    omega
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
  have hτcube : τ ^ (3 : ℕ) ≤ (1 / 216 : ℝ) := by
    rw [pisotBalance_cube hLp.le hVp.le]
    calc
      L * V ≤ (Cs * log (nu d Y)) * V := mul_le_mul_of_nonneg_right hstep hVp.le
      _ = Cs * C₀ * (log (nu d Y) * budgetWeight (nu d Y)) := by dsimp [V]; ring
      _ ≤ _ := hsmall
  have hτsmall : τ ≤ 1 / 6 := by
    by_contra hbad
    have hb := pow_lt_pow_left₀ (lt_of_not_ge hbad)
      (by norm_num : (0 : ℝ) ≤ 1 / 6) (by decide : (3 : ℕ) ≠ 0)
    norm_num at hb
    linarith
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

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.pisot_balance_scales_of_mass

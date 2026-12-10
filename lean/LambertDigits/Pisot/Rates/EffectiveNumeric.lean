import LambertDigits.Pisot.Rates.EffectiveBalance
import LambertDigits.Rates.Pisot.NumericWordRate

/-! # Finite scalar optimization of the Pisot word discrepancy

`thm:rate-pisot`: the exact optimized coefficient is valid at
all masses beyond the explicitly defined numerical threshold.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical
namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- The finite retained-name correction is at most the mixing reserve. -/
theorem retained_name_residual_le_inverse_at (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {Cstep A B : ℝ} (hCstep : 0≤Cstep) (hA : 0≤A) (hB : 0≤B) (Y : ℕ)
    (hn : max 1 (2 * Cstep * (4 * A + B)) ≤ nu d Y)
    (hp : (nu d Y)^3 ≤ lambda d Y) : ∀ L : ℝ, 0≤L → L≤Cstep*log (nu d Y) →
      log 2*L/(ell d Y:ℝ)*(A*log ((ell d Y:ℝ)+1)+B)≤1/(2*nu d Y) := by
  let Ccost := 4*A+B
  have hCcost : 0≤Ccost := by dsimp [Ccost]; positivity
  intro L hL hLbound
  have hpow := hp
  have hn1 : 1≤nu d Y := (le_max_left _ _).trans hn
  have hn0 := activeNu_pos d (Y:ℝ)
  have hm := d.activeScale_pos (Y:ℝ)
  have he := hm.trans_le (lambda_le_ell d Y)
  have hL' : L≤Cstep*nu d Y :=
    hLbound.trans (mul_le_mul_of_nonneg_left (log_le_self hn0.le) hCstep)
  have hratio : (A*log ((ell d Y:ℝ)+1)+B)/(ell d Y:ℝ)≤Ccost/lambda d Y := by
    have hl := mul_le_mul_of_nonneg_left (retained_log_ratio_le_inv_mass d Y) hA
    have hb := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm (lambda_le_ell d Y)) hB
    calc
      _ = A*(log ((ell d Y:ℝ)+1)/(ell d Y:ℝ))+B*(1/(ell d Y:ℝ)) := by ring
      _ ≤ A*(4/lambda d Y)+B*(1/lambda d Y) := add_le_add hl hb
      _ = Ccost/lambda d Y := by dsimp [Ccost]; ring
  have hln : 0≤log (2:ℝ) := (log_pos (by norm_num : (1:ℝ)<2)).le
  have hln1 : log (2:ℝ)≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hmain : log 2*L/(ell d Y:ℝ)*(A*log ((ell d Y:ℝ)+1)+B) ≤
      Cstep*Ccost*nu d Y/lambda d Y := by
    calc
      _ = (log 2*L)*((A*log ((ell d Y:ℝ)+1)+B)/(ell d Y:ℝ)) := by ring
      _ ≤ (log 2*L)*(Ccost/lambda d Y) := mul_le_mul_of_nonneg_left hratio (mul_nonneg hln hL)
      _ ≤ L*(Ccost/lambda d Y) := mul_le_mul_of_nonneg_right
        (by nlinarith : log 2*L≤L) (div_nonneg hCcost hm.le)
      _ ≤ (Cstep*nu d Y)*(Ccost/lambda d Y) :=
        mul_le_mul_of_nonneg_right hL' (div_nonneg hCcost hm.le)
      _ = _ := by ring
  apply hmain.trans
  have hpow' : (nu d Y)^3≤lambda d Y := by simpa only [rpow_ofNat] using hpow
  have hnum := mul_nonneg (mul_nonneg hCstep hCcost) hn0.le
  have hd := div_le_div_of_nonneg_left hnum (pow_pos hn0 3) hpow'
  have hconst : 2*Cstep*Ccost≤nu d Y := (le_max_right _ _).trans hn
  apply hd.trans
  apply (div_le_div_iff₀ (pow_pos hn0 3) (by positivity : 0<2*nu d Y)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hconst (sq_nonneg (nu d Y))]

/-- The fully explicit optimized scalar bound at every larger active mass. -/
theorem numeric_pisot_word_rate_of_mass (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {C θ K C₀ A B : ℝ} (hC : 1≤C) (hθ0 : 0<θ) (hθ1 : θ<1)
    (hK : 0<K) (hC₀ : 2≤C₀) (hA : 0≤A) (hB : 0≤B)
    (mass : ℝ) (Y : ℕ)
    (hmass : pisotNaturalMassThreshold d C θ K C₀ A B mass ≤ lambda d Y) :
      let ν:=nu d Y
      let s:=pisotWordCutoff K ν
      let g:=pisotMixingGap C θ ν
      let V:=C₀*budgetWeight ν
      let τ:=pisotBalance ((s+g:ℕ):ℝ) V
      ∀ r : ℕ, r≤s → ∀ E : ℝ, 0≤E → E≤V →
        3*τ+2*(ell d Y:ℝ)/Y+
          sqrt (log 2/2*((2*(r+g:ℕ)/(ell d Y:ℝ))*
            (3*(ell d Y:ℝ)*E/τ+A*log ((ell d Y:ℝ)+1)+B)+logb 2 (1+C*θ^g))) ≤
        (5 * (pisotStepConstant C θ K * C₀) ^ (1 / 3 : ℝ) + 4) * pisotWordRate ν := by
  let Cs := pisotStepConstant C θ K
  have hCs : 0 < Cs := pisotStepConstant_pos hC hθ0 hθ1 hK
  have hC₀p : 0 < C₀ := by linarith
  have harith : arithmeticMassThreshold d 2 ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hν := nu_ge_pisotWordThreshold d C θ K C₀ A B mass Y hmass
  have hn : exp 1 ≤ nu d Y := (le_max_left _ _).trans hν
  have hname : ∀ L : ℝ, 0 ≤ L → L ≤ Cs * log (nu d Y) →
      log 2 * L / (ell d Y : ℝ) * (A * log ((ell d Y : ℝ) + 1) + B) ≤
        1 / (2 * nu d Y) := by
    apply retained_name_residual_le_inverse_at d hCs.le hA hB Y
    · apply max_le
      · exact (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hn
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hν))
    · exact nu_cube_le_lambda_of_mass d Y harith
  have hscales := pisot_balance_scales_of_mass d hC hθ0 hθ1 hK hC₀ A B mass Y hmass
  have hw : budgetWeight (nu d Y) ≤ (1 / 2 : ℝ) :=
    (weighted_budget_le_half_at ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hν))))).1
  have hn1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hn
  have hboundary : (ell d Y : ℝ) / Y ≤ pisotWordRate (nu d Y) := by
    have hb := wordBoundary_le_budget_of_mass d 2 Y harith
    have hroot : budgetWeight (nu d Y) ≤ wordRate (nu d Y) := by
      rw [wordRate_eq_budget_root hn1]
      exact self_le_rpow_of_le_one (budgetWeight_nonneg hn1) (by linarith) (by norm_num)
    exact hb.trans (hroot.trans (wordRate_le_pisotWordRate hn))
  have hell : 0 < ell d Y := by have := word_length_ge_two d Y; omega
  dsimp only
  let s:=pisotWordCutoff K (nu d Y)
  let g:=pisotMixingGap C θ (nu d Y)
  let L : ℝ := ((s+g:ℕ):ℝ)
  let V:=C₀*budgetWeight (nu d Y)
  let τ:=pisotBalance L V
  let cost:=A*log ((ell d Y:ℝ)+1)+B
  let R:=log 2*L/(ell d Y:ℝ)*cost+1/(2*nu d Y)
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hn
  have hnp:=activeNu_pos d (Y:ℝ)
  have hLp : 0<L := by
    dsimp only [L]
    exact_mod_cast (show 0<s+g by have hs:=hscales.1; omega)
  have hVp : 0<V := hscales.2.1
  have hstep : L≤Cs*log (nu d Y) := pisot_cutoff_gap_le_log hC hθ0 hθ1 hK hn
  have hτrate : τ≤(Cs*C₀)^(1/3:ℝ)*pisotWordRate (nu d Y) :=
    pisotBalance_le_rate hn hC₀p.le hCs.le hLp.le hVp.le hstep le_rfl
  have hname' : log 2*L/(ell d Y:ℝ)*cost≤1/(2*nu d Y) := hname L hLp.le hstep
  have hR : R≤2*(1/(2*nu d Y)) := by dsimp only [R]; linarith
  have hsqrt : sqrt R≤2*pisotWordRate (nu d Y) := by
    have hs : sqrt R≤2*sqrt (1/(2*nu d Y)) := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      have hx : 0≤1/(2*nu d Y) := by positivity
      nlinarith [sq_sqrt hx]
    exact hs.trans (mul_le_mul_of_nonneg_left (inverse_sqrt_le_pisotWordRate hn) (by norm_num))
  have hcost : 0≤cost := by
    have hl : 0≤log ((ell d Y:ℝ)+1) := log_nonneg (by linarith [(Nat.cast_nonneg (ell d Y) : (0:ℝ)≤ell d Y)])
    exact add_nonneg (mul_nonneg hA hl) hB
  intro r hr E hE hEV
  have hqL : ((r+g:ℕ):ℝ)≤L := by
    dsimp only [L,s]
    exact_mod_cast Nat.add_le_add_right hr g
  have hh := pisot_finite_balance (q:=(r+g:ℕ)) (L:=L) (ell:=(ell d Y:ℝ))
    (cost:=cost) (mix:=logb 2 (1+C*θ^g)) (boundary:=2*(ell d Y:ℝ)/Y)
    (Nat.cast_nonneg _) hqL hLp (Nat.cast_pos.mpr hell) hE hEV hVp hcost hnp
    (pisotMixingGap_log_bound hC hθ0 hθ1 hn1)
  change 3*τ+2*(ell d Y:ℝ)/Y+_≤_ at hh
  have hgoal : 5*τ+2*(ell d Y:ℝ)/Y+sqrt R≤
      (5*(Cs*C₀)^(1/3:ℝ)+4)*pisotWordRate (nu d Y) := by
    have hb := mul_le_mul_of_nonneg_left hboundary (by norm_num : (0:ℝ)≤2)
    have hb' : 2*(ell d Y:ℝ)/Y≤2*pisotWordRate (nu d Y) := by convert hb using 1 <;> ring
    calc
      _ ≤ 5*((Cs*C₀)^(1/3:ℝ)*pisotWordRate (nu d Y))+
          2*pisotWordRate (nu d Y)+2*pisotWordRate (nu d Y) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hτrate (by norm_num)) hb') hsqrt
      _ = _ := by ring
  convert hh.trans hgoal using 1 <;> congr 2 <;> ring

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.retained_name_residual_le_inverse_at

#print axioms LambertDigits.Pisot.Rates.numeric_pisot_word_rate_of_mass

import LambertDigits.Rates.Pisot.RateOptimization
import LambertDigits.Rates.Pisot.AlphabetScales
import LambertDigits.Rates.BudgetComparison
import LambertDigits.Rates.BasicRates

/-! # Absorbing the actual finite name and position errors in the Pisot rate -/
noncomputable section
open Filter Real LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ}

def pisotStepConstant (C θ K : ℝ) : ℝ := K+2+(log C+1)/log (1/θ)

theorem pisotStepConstant_pos {C θ K : ℝ} (hC : 1≤C)
    (hθ0 : 0<θ) (hθ1 : θ<1) (hK : 0<K) : 0<pisotStepConstant C θ K := by
  have hd : 0<log (1/θ) := by rw [one_div,log_inv]; linarith [log_neg hθ0 hθ1]
  have hl := log_nonneg hC
  unfold pisotStepConstant
  positivity

theorem pisot_cutoff_gap_le_log {C θ K ν : ℝ} (hC : 1≤C)
    (hθ0 : 0<θ) (hθ1 : θ<1) (hK : 0<K) (hν : exp 1≤ν) :
    ((pisotWordCutoff K ν + pisotMixingGap C θ ν : ℕ):ℝ) ≤
      pisotStepConstant C θ K * log ν := by
  have hs := (pisotWordCutoff_bounds hK hν).2
  have hg := pisotMixingGap_le_log hC hθ0 hθ1 hν
  rw [Nat.cast_add]
  unfold pisotStepConstant
  nlinarith

/-- The actual retained name-count term is smaller than the mixing term. -/
theorem retained_name_residual_le_inverse (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {Cstep A B : ℝ} (hCstep : 0≤Cstep) (hA : 0≤A) (hB : 0≤B) :
    ∀ᶠ Y in atTop, ∀ L : ℝ, 0≤L → L≤Cstep*log (nu d Y) →
      log 2*L/(ell d Y:ℝ)*(A*log ((ell d Y:ℝ)+1)+B)≤1/(2*nu d Y) := by
  let Ccost := 4*A+B
  have hCcost : 0≤Ccost := by dsimp [Ccost]; positivity
  filter_upwards [(nu_tendsto d).eventually_ge_atTop (max 1 (2*Cstep*Ccost)),
    nu_rpow_le_lambda_eventually d 3] with Y hn hpow L hL hLbound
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

/-- The endpoint logarithm only enlarges the integer-base rate. -/
theorem wordRate_le_pisotWordRate {ν : ℝ} (hν : exp 1≤ν) :
    wordRate ν≤pisotWordRate ν := by
  have hn : 0≤ν := (exp_pos 1).le.trans hν
  have hl : 1≤log ν := by simpa only [log_exp] using log_le_log (exp_pos 1) hν
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hl (by norm_num : (1/3:ℝ)≤2/3)) (rpow_nonneg hn _)

/-- Every literal position error is below the final Pisot majorant. -/
theorem retained_boundary_le_pisotWordRate (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (ell d Y:ℝ)/Y≤pisotWordRate (nu d Y) := by
  filter_upwards [wordBoundary_le_budget_eventually d,
    (nu_tendsto d).eventually_ge_atTop (exp 1),
    (budgetWeight_tendsto_zero.comp (nu_tendsto d)).eventually_le_const (by norm_num : (0:ℝ)<1)]
    with Y hb hn hw
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hn
  have hroot : budgetWeight (nu d Y)≤wordRate (nu d Y) := by
    rw [wordRate_eq_budget_root hn1]
    exact self_le_rpow_of_le_one (budgetWeight_nonneg hn1) hw (by norm_num)
  exact hb.trans (hroot.trans (wordRate_le_pisotWordRate hn))

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.retained_name_residual_le_inverse

import LambertDigits.Arithmetic.Model.ModelErrorUniform
import LambertDigits.Rates.ExplicitPowerThresholds

/-! An explicit uniform threshold for the genuine finite model-error majorant. -/
namespace LambertDigits.Rates.EffectiveSieve
noncomputable section
open Real LambertDigits.Arithmetic.Model

/-- A fully explicit sufficient lower bound for log N. -/
def modelLogThreshold : ℝ := max (exp 1) (max ((544*384:ℝ)^2) (48*120*16^5))

/-- The variable logarithm exponent is dominated at every later scale. -/
theorem model_log_domination_at {u : ℝ} (hu : modelLogThreshold≤u) :
    34*log u^4≤u/16 := by
  have hu1 : 1≤u := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans
    ((le_max_left _ _).trans hu)
  have husq : (544*384:ℝ)^2≤u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hlog := LambertDigits.Rates.log_pow_le_factorial_rpow hu1 (by norm_num : (0:ℝ)<1/2) 4
  have heq : ((4:ℕ).factorial:ℝ)*(1/2:ℝ)^(-((4:ℕ):ℝ))=384 := by norm_num
  rw [←sqrt_eq_rpow,heq] at hlog
  have hs : (544*384:ℝ)≤sqrt u :=
    (le_sqrt (by norm_num) (by linarith)).mpr husq
  have hmul := mul_le_mul_of_nonneg_right hs (sqrt_nonneg u)
  rw [mul_self_sqrt (by linarith : 0≤u)] at hmul
  nlinarith

/-- The exponentially decaying second factor is bounded uniformly beyond
an explicit constant from the fifth exponential-series term. -/
theorem model_exp_domination_at {u : ℝ} (hu : modelLogThreshold≤u) :
    48*u^4*exp (-(u/16))≤1 := by
  have hu1 : 1≤u := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans
    ((le_max_left _ _).trans hu)
  have hu0 : 0<u := by linarith
  have hub : (48*120*16^5:ℝ)≤u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have he' : exp (-(u/16))≤120*16^5*u^(-(5:ℝ)) := by
    convert LambertDigits.Rates.exp_neg_rpow_le_factorial (α:=1) hu0 (by norm_num : (0:ℝ)<1/16) 5 using 1 <;>
      norm_num [rpow_one,div_eq_mul_inv] <;> ring
  calc
    _ ≤ 48*u^4*(120*16^5*u^(-(5:ℝ))) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = (48*120*16^5)/u := by
      rw [rpow_neg hu0.le,rpow_ofNat]
      field_simp <;> ring
    _ ≤ 1 := (div_le_one hu0).mpr hub

/-- The full model majorant has its exact 3/xi^4 bound at a literal explicit threshold. -/
theorem modelErrorAppendix_le_explicit {N ξ : ℝ}
    (hN : exp modelLogThreshold≤N) (hξ : 2≤ξ)
    (hξup : ξ≤2*log (log N)) : modelErrorAppendix N ξ≤3/ξ^4 := by
  have hN0 : 0<N := (exp_pos _).trans_le hN
  have hu : modelLogThreshold≤log N := by
    simpa only [log_exp] using log_le_log (exp_pos _) hN
  have hlogN : exp 1≤log N := (le_max_left _ _).trans hu
  have hu0 : 0<log N := (exp_pos _).trans_le hlogN
  have hlog : 1≤log (log N) := by
    simpa only [log_exp] using log_le_log (exp_pos _) hlogN
  have hξ0 : 0<ξ := by linarith
  have hξu : ξ≤2*log N :=
    hξup.trans (mul_le_mul_of_nonneg_left (log_le_self hu0.le) (by norm_num))
  have hpow := pow_le_pow_left₀ hξ0.le hξu 4
  have hpow' : ξ^4≤16*log N^4 := by nlinarith
  have hweighted := mul_le_mul_of_nonneg_right hpow'
    (show 0≤3*exp (-(log N/16)) by positivity)
  have htail := model_exp_domination_at hu
  have hmiddle := model_error_middle_term_le_exp hN0 hu0 hlog hξ0.le hξup
    (model_log_domination_at hu)
  have hmid : 3*rpow N (-1/8)*rpow (2*log N) (2*ξ^3+1)≤1/ξ^4 := by
    apply hmiddle.trans
    exact (le_div_iff₀ (pow_pos hξ0 4)).mpr (by nlinarith)
  have hfirst := model_error_first_term_le hξ
  have hlast := model_error_third_term_le hξ
  unfold modelErrorAppendix
  calc
    _ ≤ 1/ξ^4+1/ξ^4+1/ξ^4 := add_le_add (add_le_add hfirst hmid) hlast
    _ = _ := by ring

end
end LambertDigits.Rates.EffectiveSieve

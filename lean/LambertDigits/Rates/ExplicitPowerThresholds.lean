import LambertDigits.Rates.Parameters
import Mathlib.Analysis.Complex.Exponential

/-! Elementary effective scalar thresholds for the word-discrepancy rate. -/
namespace LambertDigits.Rates
open Real
noncomputable section

/-- The factorial majorant from the exponential series, with every coefficient retained. -/
theorem log_pow_le_factorial_rpow {t b : ℝ} (ht : 1≤t) (hb : 0<b) (j : ℕ) :
    (log t)^j≤(j.factorial:ℝ)*b^(-((j:ℝ)))*t^b := by
  have ht0 : 0<t := by linarith
  have hlog := log_nonneg ht
  have h := pow_div_factorial_le_exp (b*log t) (mul_nonneg hb.le hlog) j
  have hfac : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [mul_pow] at h
  have he : exp (b*log t)=t^b := by rw [rpow_def_of_pos ht0];congr 1;ring
  rw [he] at h
  have hp : (0:ℝ)<b^j := pow_pos hb j
  have h' := (div_le_iff₀ hfac).mp h
  calc
    (log t)^j≤(t^b*(j.factorial:ℝ))/(b^j) := (le_div_iff₀ hp).mpr (by nlinarith only [h'])
    _ = _ := by rw [rpow_neg hb.le,rpow_natCast]; ring

/-- Every stretched exponential is bounded by an explicit inverse power. -/
theorem exp_neg_rpow_le_factorial {t b α : ℝ} (ht : 0<t) (hb : 0<b)
    (m : ℕ) :
    exp (-(b*t^α))≤(m.factorial:ℝ)*b^(-((m:ℝ)))*t^(-(α*(m:ℝ))) := by
  have hp : 0<b*t^α := mul_pos hb (rpow_pos_of_pos ht _)
  have h := pow_div_factorial_le_exp (b*t^α) hp.le m
  have hfac : (0:ℝ)<m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hm : 0<(b*t^α)^m/m.factorial := by positivity
  have hi := one_div_le_one_div_of_le hm h
  simp only [one_div,←exp_neg] at hi
  have he : ((b*t^α)^m/(m.factorial:ℝ))⁻¹ =
      (m.factorial:ℝ)*b^(-((m:ℝ)))*t^(-(α*(m:ℝ))) := by
    rw [inv_div,mul_pow,rpow_neg hb.le,rpow_natCast,rpow_neg ht.le]
    have hp : (t^α)^m=t^(α*(m:ℝ)) := by rw [←rpow_natCast,←rpow_mul ht.le]
    rw [hp]
    ring
  exact hi.trans_eq he

/-- An explicit scalar threshold for a pure inverse-power error. -/
def inversePowerThreshold (C ε : ℝ) : ℝ := max 1 ((max 0 C)^(1/ε))

/-- Once this threshold is passed the coefficient times the inverse power is at most one. -/
theorem inverse_power_le_one_of_threshold {C ε t : ℝ}
    (hε : 0<ε) (ht : inversePowerThreshold C ε≤t) : C*t^(-ε)≤1 := by
  have ht1 : 1≤t := (le_max_left _ _).trans ht
  have ht0 : 0<t := by linarith
  have hC : C≤max 0 C := le_max_right _ _
  have hbase : 0≤max 0 C := le_max_left _ _
  have hroot : (max 0 C)^(1/ε)≤t := (le_max_right _ _).trans ht
  have hp := rpow_le_rpow (rpow_nonneg hbase _) hroot hε.le
  rw [←rpow_mul hbase,one_div_mul_cancel hε.ne',rpow_one] at hp
  rw [rpow_neg ht0.le,←div_eq_mul_inv]
  exact (div_le_one (rpow_pos_of_pos ht0 _)).mpr (hC.trans hp)

end
end LambertDigits.Rates

import LambertDigits.Rates.Pisot.ArithmeticRateScales
import LambertDigits.Rates.RealRate

/-! # The literal logarithmic cutoff controls all longer reference words -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

/-- The ceiling cutoff makes every sufficiently long Gibbs cylinder
smaller than the inverse active logarithmic mass. -/
theorem pisotWordCutoff_power_bound {β K ν : ℝ} (hβ : 1<β)
    (hK : 1≤K*log β) (hν : 1≤ν) :
    1/β^(pisotWordCutoff K ν)≤1/ν := by
  have hβ0 : 0<β := by linarith
  have hn : 0<ν := by linarith
  have hlβ:=log_pos hβ
  have hlν:=log_nonneg hν
  have hceil := mul_le_mul_of_nonneg_left (Nat.le_ceil (K*log ν)) hlβ.le
  have hbase := mul_le_mul_of_nonneg_right hK hlν
  have he : log ν≤log β*(pisotWordCutoff K ν:ℝ) := by
    change log β*(K*log ν)≤log β*(pisotWordCutoff K ν:ℝ) at hceil
    nlinarith
  have hp : ν≤β^(pisotWordCutoff K ν) := by
    rw [←rpow_natCast,rpow_def_of_pos hβ0]
    simpa only [exp_log hn] using exp_le_exp.mpr he
  exact one_div_le_one_div_of_le hn hp

/-- Every longer-word reference tail is bounded by the same endpoint rate. -/
theorem pisotWordCutoff_reference_tail {β K ν Cmass : ℝ} (hβ : 1<β)
    (hK : 1≤K*log β) (hν : exp 1≤ν) (hCmass : 0≤Cmass) :
    Cmass/β^(pisotWordCutoff K ν)≤Cmass*pisotWordRate ν := by
  have hn1 : 1≤ν := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hh := (pisotWordCutoff_power_bound hβ hK hn1).trans
    ((inv_le_wordRate hν).trans (wordRate_le_pisotWordRate hν))
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh hCmass

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.pisotWordCutoff_reference_tail

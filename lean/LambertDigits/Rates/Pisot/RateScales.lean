import LambertDigits.Rates.RateMonotone
import LambertDigits.Rates.Pisot.ParryMixing

/-! # Literal logarithmic gap and cutoff for the corrected Pisot rate -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

/-- The Pisot word-window rate. -/
def pisotWordRate (ν : ℝ) : ℝ :=
  ν ^ (-wordExponent) * (log ν) ^ (2/3:ℝ)

/-- Literal logarithmic mixing gap; `C ≥ 1` is the corrected hypothesis. -/
def pisotMixingGap (C θ ν : ℝ) : ℕ := ⌈log (C*ν)/log (1/θ)⌉₊

/-- Literal logarithmic cutoff used uniformly for short and long words. -/
def pisotWordCutoff (K ν : ℝ) : ℕ := ⌈K*log ν⌉₊

theorem pisotWordRate_nonneg {ν : ℝ} (hν : 1≤ν) : 0≤pisotWordRate ν :=
  mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (log_nonneg hν) _)

theorem pisotWordRate_eq_cube_root {ν : ℝ} (hν : 1≤ν) :
    pisotWordRate ν = (log ν*budgetWeight ν)^(1/3:ℝ) := by
  have hn : 0≤ν := by linarith
  have hl := log_nonneg hν
  rw [budgetWeight,mul_left_comm (log ν),mul_rpow (rpow_nonneg hn _) (mul_nonneg hl hl)]
  rw [←rpow_mul hn, mul_rpow hl hl, ←rpow_add' hl]
  · unfold pisotWordRate wordExponent
    congr 1 <;> congr 1 <;> ring
  · norm_num

theorem pisotWordRate_eq_log_ratio {ν : ℝ} (hν : 1≤ν) :
    pisotWordRate ν = (log ν / ν^(budgetExponent/2))^(2/3:ℝ) := by
  have hn : 0≤ν := by linarith
  rw [div_rpow (log_nonneg hν) (rpow_nonneg hn _), ←rpow_mul hn]
  unfold pisotWordRate wordExponent
  rw [rpow_neg hn]
  have he : budgetExponent/2*(2/3:ℝ)=budgetExponent/3 := by ring
  rw [he]
  ring

theorem pisotWordRate_tendsto_zero : Tendsto pisotWordRate atTop (𝓝 0) := by
  have hp := budgetExponent_pos
  have h := (isLittleO_log_rpow_atTop (show 0<budgetExponent/2 by positivity)).tendsto_div_nhds_zero
  have hh := h.rpow_const (Or.inr (by norm_num : (0:ℝ)≤2/3))
  simp only [zero_rpow (by norm_num : (2/3:ℝ)≠0)] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with ν hν
  exact (pisotWordRate_eq_log_ratio hν).symm

theorem pisotWordRate_antitoneOn :
    AntitoneOn pisotWordRate (Set.Ici (exp (2/budgetExponent))) := by
  intro x hx y hy hxy
  have hp := budgetExponent_pos
  have hh : 0<budgetExponent/2 := by positivity
  have he : (budgetExponent/2)⁻¹=2/budgetExponent := by ring
  have hx1 : 1≤x := (one_le_exp (by positivity : 0≤2/budgetExponent)).trans hx
  have hy1 : 1≤y := hx1.trans hxy
  rw [pisotWordRate_eq_log_ratio hx1,pisotWordRate_eq_log_ratio hy1]
  apply rpow_le_rpow (div_nonneg (log_nonneg hy1) (rpow_nonneg (by linarith) _)) _ (by norm_num)
  exact log_div_self_rpow_antitoneOn hh (he ▸ hx) (he ▸ hy) hxy

/-- The literal gap reduces the actual mixing factor to at most `1/ν`. -/
theorem pisotMixingGap_decay {C θ ν : ℝ} (hC : 1≤C)
    (hθ0 : 0<θ) (hθ1 : θ<1) (hν : 1≤ν) :
    C*θ^(pisotMixingGap C θ ν)≤1/ν := by
  have hC0 : 0<C := by linarith
  have hn : 0<ν := by linarith
  have hlθ := log_neg hθ0 hθ1
  have hg := rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (Nat.le_ceil (log (C*ν)/log (1/θ)))
  rw [rpow_natCast] at hg
  have he : θ^(log (C*ν)/log (1/θ))=(C*ν)⁻¹ := by
    rw [rpow_def_of_pos hθ0]
    rw [one_div,log_inv]
    have he : log θ*(log (C*ν)/(-log θ)) = -log (C*ν) := by field_simp [hlθ.ne] <;> ring
    rw [he,exp_neg,exp_log (mul_pos hC0 hn)]
  rw [he] at hg
  have hm := mul_le_mul_of_nonneg_left hg hC0.le
  apply hm.trans_eq
  field_simp [hC0.ne',hn.ne']
  <;> ring

/-- Natural-log mixing estimate expressed in the frame's entropy bits. -/
theorem pisotMixingGap_log_bound {C θ ν : ℝ} (hC : 1≤C)
    (hθ0 : 0<θ) (hθ1 : θ<1) (hν : 1≤ν) :
    logb 2 (1+C*θ^(pisotMixingGap C θ ν))≤1/(ν*log 2) := by
  have hu : 0≤C*θ^(pisotMixingGap C θ ν) := mul_nonneg (by linarith) (pow_nonneg hθ0.le _)
  have hl := log_le_sub_one_of_pos (show 0<1+C*θ^(pisotMixingGap C θ ν) by linarith)
  have hd := pisotMixingGap_decay hC hθ0 hθ1 hν
  rw [logb]
  have hh := div_le_div_of_nonneg_right (show log (1+C*θ^pisotMixingGap C θ ν)≤1/ν by linarith)
    (log_pos (by norm_num : (1:ℝ)<2)).le
  convert hh using 1 <;> ring

theorem pisotMixingGap_le_log {C θ ν : ℝ} (hC : 1≤C)
    (hθ0 : 0<θ) (hθ1 : θ<1) (hν : exp 1≤ν) :
    (pisotMixingGap C θ ν:ℝ) ≤ (1+(log C+1)/log (1/θ))*log ν := by
  have hC0 : 0<C := by linarith
  have hn : 0<ν := (exp_pos 1).trans_le hν
  have hn1 : 1≤ν := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hlogν : 1≤log ν := by simpa only [log_exp] using log_le_log (exp_pos 1) hν
  have hden : 0<log (1/θ) := by rw [one_div,log_inv]; linarith [log_neg hθ0 hθ1]
  have harg : 0≤log (C*ν)/log (1/θ) := div_nonneg (log_nonneg (by nlinarith : 1≤C*ν)) hden.le
  have hceil := (Nat.ceil_lt_add_one harg).le
  change (pisotMixingGap C θ ν:ℝ) ≤ log (C*ν)/log (1/θ)+1 at hceil
  rw [log_mul hC0.ne' hn.ne'] at hceil
  apply hceil.trans
  have hcν := mul_le_mul_of_nonneg_left hlogν (log_nonneg hC)
  calc
    _ ≤ ((log C+1)*log ν)/log (1/θ)+log ν :=
      add_le_add (div_le_div_of_nonneg_right (by nlinarith) hden.le) hlogν
    _ = _ := by ring

theorem pisotWordCutoff_bounds {K ν : ℝ} (hK : 0<K) (hν : exp 1≤ν) :
    0<pisotWordCutoff K ν ∧ (pisotWordCutoff K ν:ℝ)≤(K+1)*log ν := by
  have hl : 1≤log ν := by simpa only [log_exp] using log_le_log (exp_pos 1) hν
  have hp : 0<K*log ν := mul_pos hK (by linarith)
  constructor
  · exact Nat.ceil_pos.mpr hp
  · have hh := (Nat.ceil_lt_add_one hp.le).le
    change (pisotWordCutoff K ν:ℝ)≤K*log ν+1 at hh
    nlinarith

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.pisotMixingGap_decay
#print axioms LambertDigits.Rates.Pisot.pisotWordRate_antitoneOn

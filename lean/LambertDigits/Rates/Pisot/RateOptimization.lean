import LambertDigits.Rates.Pisot.RateScales

/-! # Cubic balancing of the literal Pisot word bound -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

/-- The good-dilation parameter for the logarithmic Pisot word cutoff. -/
def pisotBalance (L V : ℝ) : ℝ := (L*V)^(1/3:ℝ)

theorem pisotBalance_pos {L V : ℝ} (hL : 0<L) (hV : 0<V) : 0<pisotBalance L V :=
  rpow_pos_of_pos (mul_pos hL hV) _

theorem pisotBalance_cube {L V : ℝ} (hL : 0≤L) (hV : 0≤V) :
    pisotBalance L V ^ (3:ℕ) = L*V := by
  unfold pisotBalance
  rw [←rpow_natCast,←rpow_mul (mul_nonneg hL hV)]
  norm_num

theorem pisotBalance_main {L V : ℝ} (hL : 0<L) (hV : 0<V) :
    L*V/pisotBalance L V = pisotBalance L V ^ (2:ℕ) := by
  apply (div_eq_iff (pisotBalance_pos hL hV).ne').mpr
  nlinarith [pisotBalance_cube hL.le hV.le]

/-- The precise cubic balance of the finite word bound.
The two residual terms are the name-count loss and the actual mixing gap. -/
theorem pisot_finite_balance {q L ell E V cost mix ν boundary : ℝ}
    (hq : 0≤q) (hqL : q≤L) (hL : 0<L) (hell : 0<ell)
    (hE : 0≤E) (hEV : E≤V) (hV : 0<V) (hcost : 0≤cost)
    (hν : 0<ν) (hmix : mix≤1/(ν*log 2)) :
    3*pisotBalance L V+boundary+
      sqrt (log 2/2*((2*q/ell)*(3*ell*E/pisotBalance L V+cost)+mix)) ≤
    5*pisotBalance L V+boundary+
      sqrt (log 2*L/ell*cost+1/(2*ν)) := by
  let τ := pisotBalance L V
  let R := log 2*L/ell*cost+1/(2*ν)
  have ht : 0<τ := pisotBalance_pos hL hV
  have hln : 0<log (2:ℝ) := log_pos (by norm_num)
  have hln1 : log (2:ℝ)≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hR : 0≤R := by dsimp [R]; positivity
  have harg : log 2/2*((2*q/ell)*(3*ell*E/τ+cost)+mix) ≤ 4*τ^2+R := by
    calc
      _ ≤ log 2/2*((2*L/ell)*(3*ell*V/τ+cost)+1/(ν*log 2)) := by gcongr
      _ = 3*log 2*(L*V/τ)+R := by dsimp only [R]; field_simp <;> ring
      _ = 3*log 2*τ^2+R := by rw [pisotBalance_main hL hV]
      _ ≤ _ := by nlinarith [sq_nonneg τ]
  have hs : sqrt (log 2/2*((2*q/ell)*(3*ell*E/τ+cost)+mix)) ≤ 2*τ+sqrt R := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, harg.trans ?_⟩
    nlinarith [sq_sqrt hR,sqrt_nonneg R]
  change 3*τ+boundary+_≤5*τ+boundary+sqrt R
  linarith

/-- The literal cutoff and gap turn the cubic balance into the printed
`ν^(-p/3) (log ν)^(2/3)` majorant. -/
theorem pisotBalance_le_rate {ν C₀ Cstep L V : ℝ}
    (hν : exp 1≤ν) (hC₀ : 0≤C₀) (hCstep : 0≤Cstep)
    (hL : 0≤L) (hV : 0≤V) (hstep : L≤Cstep*log ν)
    (hbudget : V≤C₀*budgetWeight ν) :
    pisotBalance L V ≤ (Cstep*C₀)^(1/3:ℝ)*pisotWordRate ν := by
  have hn1 : 1≤ν := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hw := budgetWeight_nonneg hn1
  have hl := log_nonneg hn1
  have hh := mul_le_mul hstep hbudget hV (mul_nonneg hCstep hl)
  have he : (Cstep*log ν)*(C₀*budgetWeight ν)=(Cstep*C₀)*(log ν*budgetWeight ν) := by ring
  rw [he] at hh
  have hr := rpow_le_rpow (mul_nonneg hL hV) hh (by norm_num : (0:ℝ)≤1/3)
  rw [mul_rpow (mul_nonneg hCstep hC₀) (mul_nonneg hl hw),←pisotWordRate_eq_cube_root hn1] at hr
  exact hr

/-- An elementary decay comparison used to absorb both square-root
mixing and finite boundary remainders. -/
theorem inverse_sqrt_le_pisotWordRate {ν : ℝ} (hν : exp 1≤ν) :
    sqrt (1/(2*ν))≤pisotWordRate ν := by
  have hn1 : 1≤ν := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hn : 0<ν := (exp_pos 1).trans_le hν
  have hl : 1≤log ν := by simpa only [log_exp] using log_le_log (exp_pos 1) hν
  have hp : wordExponent≤1/2 := by
    unfold wordExponent
    rw [budgetExponent_eq_one_sub]
    linarith [dilationExponent_pos]
  have hr : ν^(- (1/2:ℝ))≤ν^(-wordExponent) :=
    rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hs : sqrt (1/(2*ν))≤ν^(-(1/2:ℝ)) := by
    rw [rpow_neg hn.le,←sqrt_eq_rpow]
    rw [sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one]
    simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.2 hn)
      (sqrt_le_sqrt (by linarith : ν≤2*ν))
  exact (hs.trans hr).trans (le_mul_of_one_le_right (rpow_nonneg hn.le _)
    (one_le_rpow hl (by norm_num)))

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.pisot_finite_balance
#print axioms LambertDigits.Rates.Pisot.pisotBalance_le_rate

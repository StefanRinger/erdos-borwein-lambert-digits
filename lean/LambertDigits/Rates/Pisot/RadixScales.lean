import LambertDigits.Rates.Pisot.RadixEntropy

/-! Absorption of a fixed radix prefix in the actual quantitative mass budget. -/
noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- A fixed radix shift costs at most a constant times the actual retained entropy budget,
uniformly at every reading scale above the original integer scale. -/
theorem matrix_fixed_shift_cost_rate (d : MStarDataDiv a) (hA : IsPisotMatrix A β)
    (J k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ V : ℝ,(Y:ℝ)≤V→
      (1+2*(k:ℝ)/V*logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y)))/
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  have hh : 0≤logb 2 β:=logb_nonneg (by norm_num) hA.1.le
  refine ⟨1+2*k*(logb 2 β+1),by positivity,?_⟩
  have hlim:=((quantitativeMatrixAlphabetK_rate hA J).comp d.wordLengthNat_tendsto).eventually_le_const
    (show logb 2 β<logb 2 β+1 by linarith)
  filter_upwards [hlim,LambertDigits.Rates.Arithmetic.inverse_ell_le_budget_eventually d,
    LambertDigits.Rates.Arithmetic.inv_lambda_le_budget_eventually d,
    LambertDigits.Rates.Arithmetic.lambda_le_Y_eventually d,eventually_ge_atTop (2:ℕ)]
    with Y hcap hEll hW hmass hY
  intro V hV
  have hy : (0:ℝ)<Y:=by exact_mod_cast (show 0<Y by omega)
  have hv : 0<V:=hy.trans_le hV
  have hInvY : 1/(Y:ℝ)≤budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y):=
    (one_div_le_one_div_of_le (d.activeScale_pos (Y:ℝ)) hmass).trans hW
  have hInvV:1/V≤budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y):=
    (one_div_le_one_div_of_le hy hV).trans hInvY
  change logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y):ℝ)/
    (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤logb 2 β+1 at hcap
  have hm:=mul_le_mul_of_nonneg_left hcap (show 0≤2*(k:ℝ)/V by positivity)
  have hn:=mul_le_mul_of_nonneg_left hInvV (show 0≤2*(k:ℝ)*(logb 2 β+1) by positivity)
  calc
    _ = 1/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)+2*(k:ℝ)/V*
        (logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y):ℝ)/
          (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)) := by ring
    _ ≤ budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)+2*(k:ℝ)/V*(logb 2 β+1):=add_le_add hEll hm
    _ ≤ _ := by
      convert add_le_add_left hn (budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)) using 1 <;> ring

end LambertDigits.Rates.Pisot

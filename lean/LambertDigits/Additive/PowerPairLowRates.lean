import LambertDigits.Additive.PowerPairParameters
import LambertDigits.Additive.TwoKernelMeans

/-! # Vanishing rates in the actual two-frequency low replacement -/
noncomputable section
open Filter Finset Real LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the sieve
test error after summing O(lambda²) genuine exponent pairs. -/
def powerPairCouplingRate (X : ℝ) : ℝ :=
  16/lambda X^2+lambda X^2/sqrt X

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the explicit
source-rest/model error, already grouped by the summable double profiles. -/
def powerPairLowError (C R A X : ℝ) : ℝ :=
  18*R*((w X : ℝ)/L₀ X)+
  2*R*A^2*((w X : ℝ)/L₀ X)*(1/(L₀ X)^2)*powerPairCouplingRate X+
  4*C^2*A^2*(1/(L₀ X)^2)*(1/lambda X^8)+
  2*C^2*A^2*(1/(L₀ X)^2)*powerPairCouplingRate X

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
summed genuine two-site coupling errors tend to zero. -/
theorem powerPairCouplingRateTendsto :
    Tendsto powerPairCouplingRate atTop (𝓝 0) := by
  unfold powerPairCouplingRate
  have hp : Tendsto (fun X => lambda X^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ)≠0)).comp lambda_tendsto
  have hi : Tendsto (fun X => 16/lambda X^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  simpa only [powerPairCouplingRate,zero_add] using hi.add (lambdaPowerOverSqrtTendsto 2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every term
of the paper's low-frequency replacement bound vanishes at the outer scale. -/
theorem powerPairLowErrorTendsto (C R A : ℝ) :
    Tendsto (powerPairLowError C R A) atTop (𝓝 0) := by
  unfold powerPairLowError
  have hL : Tendsto (fun X => (L₀ X)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ)≠0)).comp L₀_tendsto
  have hi : Tendsto (fun X => 1/(L₀ X)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hpow : Tendsto (fun X => lambda X^8) atTop atTop :=
    (tendsto_pow_atTop (by decide : (8 : ℕ)≠0)).comp lambda_tendsto
  have hcap : Tendsto (fun X => 1/lambda X^8) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have h1 := w_div_L₀_tendsto.const_mul (18*R)
  have h2 := ((w_div_L₀_tendsto.const_mul (2*R*A^2)).mul hi).mul powerPairCouplingRateTendsto
  have h3 := (hi.const_mul (4*C^2*A^2)).mul hcap
  have h4 := (hi.const_mul (2*C^2*A^2)).mul powerPairCouplingRateTendsto
  simpa only [powerPairLowError,mul_zero,zero_mul,add_zero] using ((h1.add h2).add h3).add h4

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
finite source bound is dominated by the explicit all-scale error. -/
theorem powerPairLowErrorMajorizes {X u C R A J β : ℝ}
    (hLambda : 0<lambda X) (hL : 0<L₀ X) (hu : 0<sqrt X) (huu : sqrt X≤u)
    (hC : 0≤C) (hR : 0≤R) (hA : 0≤A) (hJ : 0≤J)
    (hcount : J≤A^2*lambda X^2) (hβ : β≤1/lambda X^10) :
    2*((R*(w X : ℝ)/(L₀ X)^3)*(9*(L₀ X)^2+J*(16/lambda X^4+1/u))+
      2*(C/L₀ X)^2*J*β+J*(C/L₀ X)^2*(16/lambda X^4+1/u))≤
        powerPairLowError C R A X := by
  have hu0 : 0<u := hu.trans_le huu
  have he : 16/lambda X^4+1/u≤16/lambda X^4+1/sqrt X := by
    gcongr
  have hen : 0≤16/lambda X^4+1/sqrt X := by positivity
  have hprod : J*(16/lambda X^4+1/u)≤(A^2*lambda X^2)*(16/lambda X^4+1/sqrt X) :=
    mul_le_mul hcount he (by positivity) (by positivity)
  have hcommon : 2*(C/L₀ X)^2*J*β≤2*(C/L₀ X)^2*(A^2*lambda X^2)*(1/lambda X^10) := by
    calc
      _ ≤ 2*(C/L₀ X)^2*J*(1/lambda X^10) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      _ ≤ _ := by gcongr
  calc
    _ ≤ 2*((R*(w X : ℝ)/(L₀ X)^3)*(9*(L₀ X)^2+
        (A^2*lambda X^2)*(16/lambda X^4+1/sqrt X))+
      2*(C/L₀ X)^2*(A^2*lambda X^2)*(1/lambda X^10)+
      (C/L₀ X)^2*((A^2*lambda X^2)*(16/lambda X^4+1/sqrt X))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ)≤2)
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hprod) (by positivity)) hcommon
      · have hh := mul_le_mul_of_nonneg_left hprod (sq_nonneg (C/L₀ X))
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
    _ = _ := by
      unfold powerPairLowError powerPairCouplingRate
      field_simp [hLambda.ne',hL.ne',hu.ne']
      ring

end LambertDigits.Additive

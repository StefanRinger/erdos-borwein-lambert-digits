import LambertDigits.Additive.NonlinearClassExceptions

/-! # Strong rates for the true nonlinear initial class failures -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both actual
initial class failures vanish with unchanged class weights and the new T. -/
theorem classFailureMassTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (classFailureMass alpha) atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2*(scale Y)^(-15 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<15)).comp scaleTendsto).const_mul 2
  have hc : Tendsto (fun Y => exp 3*
      ((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (7*nu Y))) atTop (𝓝 0) := by
    simpa only [mul_zero,scale] using (PaperArray.cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' (Eventually.of_forall (classFailureMassNonneg alpha)) ?_
    (by simpa only [zero_add] using hs.add hc)
  filter_upwards [scaleTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    offsetsCardBound ha ha3] with Y hlam hnu hcard
  exact classFailureMassSimpleBound alpha Y hlam hnu hcard

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
initial class loss remains negligible after the five powers needed by
source restoration and all nonlinear read lengths alpha<3. -/
theorem scaleFiveClassFailureTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (fun Y => (scale Y)^5*classFailureMass alpha Y) atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2*(scale Y)^(-10 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<10)).comp scaleTendsto).const_mul 2
  have hc : Tendsto (fun Y => exp 3*((scale Y)^5*
      ((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (7*nu Y)))) atTop (𝓝 0) := by
    simpa only [mul_zero,scale] using (PaperArray.lambda_five_cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' ?_ ?_ (by simpa only [zero_add] using hs.add hc)
  · filter_upwards [scaleTendsto.eventually_ge_atTop 0] with Y hY
    exact mul_nonneg (pow_nonneg hY _) (classFailureMassNonneg alpha Y)
  · filter_upwards [scaleTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
      offsetsCardBound ha ha3] with Y hlam hnu hcard
    have hh := mul_le_mul_of_nonneg_left (classFailureMassSimpleBound alpha Y hlam hnu hcard)
      (pow_nonneg (by linarith : 0≤scale Y) 5)
    have he : (scale Y)^5*(2*(scale Y)^(-15 : ℝ))=2*(scale Y)^(-10 : ℝ) := by
      calc
        _ = 2*((scale Y)^5*(scale Y)^(-15 : ℝ)) := by ring
        _ = _ := by rw [←rpow_natCast (scale Y) 5,←rpow_add (by linarith : 0<scale Y)]; norm_num
    rw [mul_add,he] at hh
    simpa only [mul_left_comm ((scale Y)^5) (exp 3)] using hh

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.scaleFiveClassFailureTendsto

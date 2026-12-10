import LambertDigits.Additive.NonlinearArithmeticExceptions
import LambertDigits.Additive.NonlinearClassExceptionRates

/-! # Strong true-source rates for the nonlinear arithmetic exclusions -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear offsets all lie below the real arithmetic source scale. -/
theorem offsetsLeSampleEventually {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    ∀ᶠ Y : ℝ in atTop,∀t∈offsets alpha Y,(t : ℝ)≤N Y := by
  filter_upwards [offsetsCardBound ha ha3,scaleTendsto.eventually_ge_atTop 1,
    window_exponent_tendsto.eventually_ge_atTop 1,N_tendsto.eventually_gt_atTop 0]
    with Y hcard hlam hratio hN t ht
  have hlam0 : 0<scale Y := by linarith
  have htcard : (t : ℝ)≤((offsets alpha Y).card : ℝ) := by
    have h := mem_range.mp ht
    rw [offsetsCard]
    exact_mod_cast h.le
  have hpow : (scale Y)^4≤log (N Y) := by
    change 1≤log (N Y)/(scale Y)^4 at hratio
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hlam0 4)).mp hratio
  exact htcard.trans (hcard.trans ((pow_le_pow_right₀ hlam (by decide : (3 : ℕ)≤4)).trans
    (hpow.trans (log_le_self hN.le))))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
large-square source mass is negligible even after five lambda powers. -/
theorem scaleFiveLargeSquareMassTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (fun Y => (scale Y)^5*largeSquareMass alpha Y) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y => 6*(scale Y)^(-4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<4)).comp scaleTendsto).const_mul 6
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [scaleTendsto.eventually_ge_atTop 0] with Y hY
    exact mul_nonneg (pow_nonneg hY _) (largeSquareMassNonneg alpha Y)
  · filter_upwards [scaleTendsto.eventually_ge_atTop 1,eventually_four_Q_le_N,
      offsetsCardBound ha ha3,offsetsLeSampleEventually ha ha3] with Y hlam hN hcard hT
    have hlam0 : 0<scale Y := by linarith
    have hP : (scale Y)^12≤(P Y : ℝ) := Nat.le_ceil _
    have hP0 : 0<P Y := by exact_mod_cast ((pow_pos hlam0 12).trans_le hP)
    have hfinite := largeSquareMassBound alpha Y hP0 hN hT
    calc
      (scale Y)^5*largeSquareMass alpha Y ≤ (scale Y)^5*(6*((offsets alpha Y).card : ℝ)/(P Y : ℝ)) := by gcongr
      _ ≤ (scale Y)^5*(6*(scale Y)^3/(scale Y)^12) := by gcongr
      _ = 6*(scale Y)^(-4 : ℝ) := by
        calc
          _ = 6*((scale Y)^8/(scale Y)^12) := by ring
          _ = _ := by
            rw [←rpow_natCast (scale Y) 8,←rpow_natCast (scale Y) 12,←rpow_sub hlam0]
            norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the common
actual rest-cap mass has the already established cubic-candidate majorant. -/
theorem restCapMassSimpleBound (alpha Y : ℝ) (hlambda : 1≤scale Y)
    (hN : 4*(Q Y : ℝ)≤N Y) (hcard : ((offsets alpha Y).card : ℝ)≤(scale Y)^3)
    (hT : ∀t∈offsets alpha Y,(t : ℝ)≤N Y)
    (hwindow : primeWindow (windowUpper Y) (3*N Y)≤6*nu Y) :
    restCapMass alpha Y≤(6*exp 3)*((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (3*nu Y)) := by
  have he : exp (((3/2 : ℝ)-1)*primeWindow (windowUpper Y) (3*N Y)+momentError (3/2))≤
      exp 3*exp (3*nu Y) := by
    rw [←exp_add]
    apply exp_le_exp.mpr
    norm_num [momentError]
    linarith
  refine (restCapMassFiniteBound alpha Y hN hT (z := (3/2 : ℝ))
    (by norm_num) (by norm_num)).trans ?_
  calc
    _ ≤ 6*(scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*(exp 3*exp (3*nu Y)) := by gcongr
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
common rest-cap failure is o(lambda^(-5)) under the unchanged AP source. -/
theorem scaleFiveRestCapMassTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (fun Y => (scale Y)^5*restCapMass alpha Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => (6*exp 3)*((scale Y)^5*
      ((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (3*nu Y)))) atTop (𝓝 0) := by
    simpa only [mul_zero,scale] using
      (PaperArray.lambda_five_cubic_cap_rate_tendsto 3).const_mul (6*exp 3)
  obtain ⟨YR,hYR⟩ := remainder_prime_window_threshold
  apply squeeze_zero' ?_ ?_ hc
  · filter_upwards [scaleTendsto.eventually_ge_atTop 0] with Y hY
    exact mul_nonneg (pow_nonneg hY _) (restCapMassNonneg alpha Y)
  · filter_upwards [scaleTendsto.eventually_ge_atTop 1,eventually_four_Q_le_N,
      offsetsCardBound ha ha3,offsetsLeSampleEventually ha ha3,eventually_ge_atTop YR]
      with Y hlam hN hcard hT hY
    have hh := mul_le_mul_of_nonneg_left
      (restCapMassSimpleBound alpha Y hlam hN hcard hT (hYR Y hY))
      (pow_nonneg (by linarith : 0≤scale Y) 5)
    simpa only [mul_left_comm ((scale Y)^5) (6*exp 3)] using hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every true
common source exception vanishes at the rate needed by nonlinear restoration. -/
theorem scaleFiveArithmeticFailureTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (fun Y => (scale Y)^5*arithmeticFailureMass alpha Y) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_
    (by simpa only [←mul_add,zero_add] using
      (scaleFiveLargeSquareMassTendsto ha ha3).add (scaleFiveRestCapMassTendsto ha ha3))
  · filter_upwards [scaleTendsto.eventually_ge_atTop 0] with Y hY
    exact mul_nonneg (pow_nonneg hY _) (arithmeticFailureMassNonneg alpha Y)
  · filter_upwards [scaleTendsto.eventually_ge_atTop 0] with Y hY
    exact mul_le_mul_of_nonneg_left (arithmeticFailureMassLe alpha Y) (pow_nonneg hY _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
common source failure mass itself vanishes, without reweighting classes. -/
theorem arithmeticFailureMassTendsto {alpha : ℝ} (ha : 0<alpha) (ha3 : alpha<3) :
    Tendsto (arithmeticFailureMass alpha) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (arithmeticFailureMassNonneg alpha)) ?_
    (scaleFiveArithmeticFailureTendsto ha ha3)
  filter_upwards [scaleTendsto.eventually_ge_atTop 1] with Y hY
  exact le_mul_of_one_le_left (arithmeticFailureMassNonneg alpha Y) (one_le_pow₀ hY)

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.scaleFiveArithmeticFailureTendsto

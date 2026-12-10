import LambertDigits.Rates.Pisot.Arithmetic.RecoveryFarTail
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryEntropy
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryCost

/-! # The quantitative optimized Pisot recovery cost

The actual two-sided recovery is at most
`3 exp(-λ) M ℓ`, with the displayed spectral choice of padding.
-/
noncomputable section
open Filter Finset Real MeasureTheory LambertDigits.Pisot.Transfer LambertDigits.Foundations.Entropy
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

/-- The complete actual moment budget is o(exp(-3λ)). -/
theorem recoveryMomentMajorant_scaled_tendsto (d : MStarDataDiv a)
    {β B ρ padding C₁ C₂ : ℝ} (v : Fin q → ℝ)
    (hβ : 1 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC₁ : 0 ≤ C₁)
    (hforward : 4 ≤ padding*(d.tailExponent*log β))
    (hbackward : 4 ≤ padding*(d.tailExponent*(-log ρ))) :
    Tendsto (fun Y : ℕ => recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y *
      exp (3*multiplicativeLambda d padding Y)) atTop (𝓝 0) := by
  have hβpow : 1 < β^d.tailExponent := one_lt_rpow hβ d.tailExponent_pos
  have hr0 : 0 < (β^d.tailExponent)⁻¹ := inv_pos.mpr (zero_lt_one.trans hβpow)
  have hr1 : (β^d.tailExponent)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβpow
  have hf := recovery_near_scaled_tendsto d hC₁ hr0.le hr1
    (recoveryPadding_forward_decay d hβ hforward)
  have hb := recovery_near_scaled_tendsto d hC₁ (rpow_nonneg hρ0.le _)
    (rpow_lt_one hρ0.le hρ1 d.tailExponent_pos)
    (recoveryPadding_backward_decay d hρ0 hρ1 hbackward)
  have hfar := recovery_far_scaled_tendsto d (sqrt_pos.2 hr0)
    (show sqrt ((β^d.tailExponent)⁻¹)<1 by simpa using sqrt_lt_sqrt hr0.le hr1)
  have hh := ((hf.add (hfar.const_mul (2*C₂*(β^d.tailExponent)⁻¹))).const_mul
    (‖v‖^d.tailExponent)).add (hb.mul_const (B^d.tailExponent))
  simp only [mul_zero,zero_mul,add_zero] at hh
  apply hh.congr
  intro Y
  unfold recoveryMomentMajorant
  ring

/-- The true averaged cube mismatch parameter is exponentially small. -/
theorem recovery_mismatch_exponential (d : MStarDataDiv a)
    {β B ρ padding C₁ C₂ : ℝ} (v : Fin q → ℝ)
    (hβ : 1 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC₁ : 0 ≤ C₁)
    (hforward : 4 ≤ padding*(d.tailExponent*log β))
    (hbackward : 4 ≤ padding*(d.tailExponent*(-log ρ))) (J : ℕ) :
    ∀ᶠ Y : ℕ in atTop,
      (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*
        recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y ≤
          exp (-2*multiplicativeLambda d padding Y) := by
  have hlim := (recoveryMomentMajorant_scaled_tendsto d (B := B) (C₂ := C₂) v hβ hρ0 hρ1 hC₁
    hforward hbackward).const_mul ((J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1)] with Y hY
  have he : exp (-3*multiplicativeLambda d padding Y)=
      1/exp (3*multiplicativeLambda d padding Y) := by rw [one_div, ← exp_neg]; congr 1; ring
  have hbound : (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*
        recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y ≤
          exp (-3*multiplicativeLambda d padding Y) := by
    rw [he]
    apply (le_div_iff₀ (exp_pos _)).mpr
    simpa only [mul_assoc] using hY
  apply hbound.trans (exp_le_exp.mpr ?_)
  have hmass := (d.activeScale_pos (Y:ℝ)).le
  change -3*d.activeScale (Y:ℝ) ≤ -2*d.activeScale (Y:ℝ)
  linarith

/-- Both recovery costs for the actual optimized
common source obey `3 exp(-λ) M ℓ`; no entropy or moment premise remains. -/
theorem recovery_entropy_exponential (d : MStarDataDiv a) (padding : ℝ)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hforward : 4 ≤ padding*(d.tailExponent*log β))
    (hbackward : 4 ≤ padding*(d.tailExponent*(-log ρ)))
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℕ in atTop,
      (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
        (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
        (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((dilations (multiplicativeD d padding Y)).card : ℝ)*
          (multiplicativeEll d padding Y : ℝ)*(3*exp (-multiplicativeLambda d padding Y)) ∧
      (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
        (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
        (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((dilations (multiplicativeD d padding Y)).card : ℝ)*
          (multiplicativeEll d padding Y : ℝ)*(3*exp (-multiplicativeLambda d padding Y)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hbound⟩ :=
    exists_recoveryMoment_bound d padding hu E hβ hB hρ0 hρ1 hv w hdecay
  have hcost := (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually
    (perturbationEntropyCost_exponential (J^q) (pow_pos hJ _))
  have hsmall := tendsto_exp_neg_atTop_nhds_zero.comp
    ((LambertDigits.Rates.Arithmetic.lambda_tendsto d).const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [hbound,hcost,
    recovery_mismatch_exponential d (B := B) (C₂ := C₂) v hβ hρ0 hρ1 hC₁.le hforward hbackward J,
    hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with Y hm hc he hs
  have hzero := recoveryMomentMajorant_nonneg d (padding := padding) v hβ hB hρ0 hρ1 hC₁.le hC₂.le Y
  have hsmall' : exp (-2*multiplicativeLambda d padding Y) ≤ 1/2 := by
    simpa only [Function.comp_def, neg_mul] using hs
  have hh := recovery_entropy_le d padding E β u v w J hJ Y
    (recoveryMomentMajorant d β B ρ padding C₁ C₂ v Y) hm (he.trans hsmall')
  have hcost' := hc _ (by positivity) he
  have hmul := mul_le_mul_of_nonneg_left hcost'
    (show 0 ≤ ((dilations (multiplicativeD d padding Y)).card : ℝ)*
      (multiplicativeEll d padding Y : ℝ) by positivity)
  exact ⟨hh.1.trans hmul,hh.2.trans hmul⟩

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.recovery_entropy_exponential

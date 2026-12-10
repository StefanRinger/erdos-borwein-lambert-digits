import LambertDigits.Pisot.Rates.RecoveryDecayAtMass
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryEntropy

/-! # Actual two-sided recovery entropy at an explicit mass threshold -/

noncomputable section
open Finset Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Rates.Effective
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- `thm:rate-pisot`: the actual two-sided recovery costs
are bounded at every scale above the explicit displayed mass term.
-/
theorem recovery_entropy_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (hpadding : 0≤padding)
    {u : ℕ→ℤ} (hu : ∀ n:ℕ, 0<n → u n=d.coeff n)
    (E : (Fin q→ℝ)≃ₗ[ℝ](Fin q→ℝ)) {β B ρ : ℝ}
    (hβ : 1<β) (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    (hforward : 4≤padding*(d.tailExponent*log β))
    (hbackward : 4≤padding*(d.tailExponent*(-log ρ)))
    {v : Fin q→ℝ} (hv : E v=β • v) (w : Fin q→ℝ)
    (hdecay : ∀ j, ‖(E^j) w‖≤B*ρ^j)
    (J : ℕ) (hJ : 0<J) (Y : ℕ)
    (hmass : recoveryMassThreshold d β B ρ padding v J≤lambda d Y) :
    (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
      (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
      (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
      ∂cubeThetaMeasure q J)≤
      ((dilations (multiplicativeD d padding Y)).card:ℝ)*
        (multiplicativeEll d padding Y:ℝ)*(3*exp (-lambda d Y)) ∧
    (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
      (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
      (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
      ∂cubeThetaMeasure q J)≤
      ((dilations (multiplicativeD d padding Y)).card:ℝ)*
        (multiplicativeEll d padding Y:ℝ)*(3*exp (-lambda d Y)) := by
  have htests := hmass
  simp only [recoveryMassThreshold,max_le_iff] at htests
  obtain ⟨harith,_,_,_,_,hL,hcost⟩ := htests
  let err := recoveryMomentMajorant d β B ρ padding
    (sourceMomentConstant d) (momentConstant d) v Y
  let p := (J:ℝ)^d.tailExponent*(q:ℝ)^d.tailExponent*err
  have herr : 0≤err := recoveryMomentMajorant_nonneg d (padding:=padding) v hβ hB hρ0 hρ1
    (sourceMomentConstant_pos d).le (momentConstant_pos d).le Y
  have hp0 : 0≤p := by dsimp [p]; positivity
  have hscaled := recovery_scaled_majorant_of_mass d v J hβ hB hρ0 hρ1 hforward hbackward Y hmass
  have hp3 : p≤exp (-3*lambda d Y) := by
    have he : exp (-3*lambda d Y)=1/exp (3*lambda d Y) := by
      rw [one_div,← exp_neg]
      congr 1
      ring
    rw [he]
    apply (le_div_iff₀ (exp_pos _)).mpr
    exact hscaled
  have hp2 : p≤exp (-2*lambda d Y) := by
    apply hp3.trans (exp_le_exp.mpr _)
    linarith
  have hhalf : exp (-2*lambda d Y)≤1/2 := by
    rw [show -2*lambda d Y=-(2*lambda d Y) by ring,exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      (show 2≤exp (2*lambda d Y) by linarith [add_one_le_exp (2*lambda d Y)])
  have hm := recovery_moment_of_mass d hpadding hu E hβ hB hρ0 hρ1 hv w hdecay Y harith
  have hh := recovery_entropy_le d padding E β u v w J hJ Y err hm (hp2.trans hhalf)
  have hc := perturbation_cost_of_mass (J^q) (pow_pos hJ _) hL
    (by simpa only [Nat.cast_pow] using hcost) hp0 hp2
  have hmul := mul_le_mul_of_nonneg_left hc
    (show 0≤((dilations (multiplicativeD d padding Y)).card:ℝ)*
      (multiplicativeEll d padding Y:ℝ) by positivity)
  exact ⟨hh.1.trans hmul,hh.2.trans hmul⟩

#print axioms recovery_entropy_of_mass

end LambertDigits.Pisot.Rates

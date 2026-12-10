import LambertDigits.Pisot.Twist.KernelTruncationMoments

/-!
# The two conditional recovery bounds for the periodic twist

The shifted-cube theorem is unchanged. It is applied to the actual twisted
common cut with the proved L1 error and the existing vanishing recovery
rate at coefficient constant K*C.
-/

noncomputable section

open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

theorem eventually_twistCube_M3 {β K C B ρ c : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) {f : ℕ → ℤ}
    (hK : 0 ≤ K) (hχbound : ∀ z : ℤ, |(χ z : ℝ)| ≤ K)
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hdecay : ∀ j, ‖pisotStableSums hβ j‖ ≤ B * ρ ^ j)
    (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℝ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass (activeArithmeticSourceSample f Y))
        (twistTruncatedCubeArray hβ χ f c J hJ Y θ) (twistTrueCubeArray hβ χ f J hJ Y θ)
        ∂cubeThetaMeasure (pisotDegree β) J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) *
          activeRecoveryRate f β (K * C) B ρ c J Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass (activeArithmeticSourceSample f Y))
        (twistTrueCubeArray hβ χ f J hJ Y θ) (twistTruncatedCubeArray hβ χ f c J hJ Y θ)
        ∂cubeThetaMeasure (pisotDegree β) J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) *
          activeRecoveryRate f β (K * C) B ρ c J Y := by
  have hsmall := (activeTruncationErrorBound_tendsto_zero (C := K * C) (B := B)
    hdiv hβ.1 hρ0 hρ1 hc hcβ hcρ).const_mul (J : ℝ)
  simp only [mul_zero] at hsmall
  filter_upwards [eventually_twistTruncationDelta_moment_le hβ χ hK hχbound hC hbound
    hdiv hB hρ0.le hρ1 hc hdecay,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with Y hmoment hε
  let x := fun n : ℕ => fun dk : ActiveCubeIndex f Y =>
    twistTruncatedReal hβ χ f c Y n dk.1.val dk.2.val
  let δ := fun n : ℕ => fun dk : ActiveCubeIndex f Y =>
    twistTruncationDelta hβ χ f c Y n dk.1.val dk.2.val
  have h := cube_array_M3 J hJ (activeArithmeticSourceSample f Y) x δ
    (η := 1) (e := activeTruncationErrorBound f β (K * C) B ρ c Y) zero_le_one le_rfl
    (fun dk => by simpa only [Real.rpow_one] using hmoment dk.1.val dk.1.property dk.2.val dk.2.isLt)
    (by simpa only [Real.rpow_one] using hε.le)
  have heq (θ : CubeTheta (pisotDegree β) J) :
      (fun n dk => cubeLabel J hJ θ.val (torusQuotient (x n dk + δ n dk))) =
        twistTrueCubeArray hβ χ f J hJ Y θ := by
    funext n dk
    exact (twistTrueCubeArray_eq hβ χ f hK hχbound hC hbound c J hJ Y θ n dk).symm
  dsimp only at h
  simp only [heq, Real.rpow_one, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_mul] at h
  exact h

/-- The exact rate used above tends to zero on the original active scale. -/
theorem twistRecoveryRate_tendsto_zero {f : ℕ → ℤ} {β K C B ρ c : ℝ}
    (hdiv : ActivePrimeDivergence f) (hβ : 1 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ) (J : ℕ) :
    Tendsto (activeRecoveryRate f β (K * C) B ρ c J) atTop (𝓝 0) :=
  activeRecoveryRate_tendsto_zero hdiv hβ hρ0 hρ1 hc hcβ hcρ J

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.eventually_twistCube_M3
#print axioms LambertDigits.Pisot.Twist.twistRecoveryRate_tendsto_zero

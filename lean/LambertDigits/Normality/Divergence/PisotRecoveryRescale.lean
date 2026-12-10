import LambertDigits.Normality.Divergence.PisotCubeRecovery
import LambertDigits.Normality.Divergence.Pisot.GrowthRescale

/-! Exact transport of the proved recovery estimate to the auxiliary
base-two datum, without changing any coefficient or output scale. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), exact common-cut identity for the
    admissibly enlarged growth constant. -/
theorem pisotPaddingNat_withGrowthPower_cut (d : MStarDataDiv a) {c : ℝ}
    (hc : 0 < c) (hc2 : c ≤ Real.log 2) (Y : ℕ) :
    (d.withGrowthPower (Real.log 2/c) (logTwo_div_cutRate_ge_one hc hc2)).pisotPaddingNat
      (Real.log 2) Y = d.pisotPaddingNat c Y := by
  exact d.tailPaddingNat_withGrowthPower_cut hc hc2 Y

/-- Paper: thm:J (Theorem 7.1), the true two-stage source is unchanged
    when only the admissible local growth constant is enlarged. -/
@[simp] theorem pisotArithmeticSourceSample_withGrowthPower (d : MStarDataDiv a)
    (r : ℝ) (hr : 1 ≤ r) (Y : ℕ) :
    (d.withGrowthPower r hr).pisotArithmeticSourceSample Y =
      d.pisotArithmeticSourceSample Y := rfl

end MStarDataDiv

/-- Paper: thm:J (Theorem 7.1), the auxiliary datum uses exactly the
    same truncated real point and the same common cut. -/
theorem pisotTruncatedReal_withGrowthPower {a q : ℕ} (d : MStarDataDiv a)
    {c : ℝ} (hc : 0 < c) (hc2 : c ≤ Real.log 2)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (Y n e k : ℕ) :
    pisotTruncatedReal (d.withGrowthPower (Real.log 2/c)
      (MStarDataDiv.logTwo_div_cutRate_ge_one hc hc2)) E β u v w (Real.log 2) Y n e k =
      pisotTruncatedReal d E β u v w c Y n e k := by
  unfold pisotTruncatedReal
  rw [MStarDataDiv.wordLengthNat_withGrowthPower, d.pisotPaddingNat_withGrowthPower_cut hc hc2]

/-- Paper: thm:J (Theorem 7.1), both recovery directions on the very
    auxiliary datum used for the signed finite arithmetic construction.
    The enlarged local growth constant changes neither series nor scale. -/
theorem exists_pisotCubeRecovery_rescaled {a q : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hc2 : c ≤ Real.log 2) {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (J : ℕ) (hJ : 0 < J) :
    let d' := d.withGrowthPower (Real.log 2/c) (MStarDataDiv.logTwo_div_cutRate_ge_one hc hc2)
    ∃ rate : ℕ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d'.pisotArithmeticSourceSample Y))
        (pisotTruncatedCubeArray d' E β u v w (Real.log 2) J hJ Y θ)
        (pisotTrueCubeArray d' E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d'.dilationNat Y)).card : ℝ) * (d'.wordLengthNat Y : ℝ) * rate Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d'.pisotArithmeticSourceSample Y))
        (pisotTrueCubeArray d' E β u v w J hJ Y θ)
        (pisotTruncatedCubeArray d' E β u v w (Real.log 2) J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d'.dilationNat Y)).card : ℝ) * (d'.wordLengthNat Y : ℝ) * rate Y := by
  dsimp only
  have harr (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      pisotTruncatedCubeArray (d.withGrowthPower (Real.log 2/c)
        (MStarDataDiv.logTwo_div_cutRate_ge_one hc hc2)) E β u v w (Real.log 2) J hJ Y θ =
      pisotTruncatedCubeArray d E β u v w c J hJ Y θ := by
    funext n ek
    unfold pisotTruncatedCubeArray
    rw [pisotTruncatedReal_withGrowthPower d hc hc2]
  have htrue (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      pisotTrueCubeArray (d.withGrowthPower (Real.log 2/c)
        (MStarDataDiv.logTwo_div_cutRate_ge_one hc hc2)) E β u v w J hJ Y θ =
      pisotTrueCubeArray d E β u v w J hJ Y θ := rfl
  simpa only [MStarDataDiv.pisotArithmeticSourceSample_withGrowthPower,
    MStarDataDiv.dilationNat_withGrowthPower, MStarDataDiv.wordLengthNat_withGrowthPower,
    harr, htrue] using exists_pisotCubeRecovery d hu E hβ hB hρ0 hρ1 hc hcβ hcρ hv w hdecay J hJ

#print axioms exists_pisotCubeRecovery_rescaled
end LambertDigits.Normality.Divergence

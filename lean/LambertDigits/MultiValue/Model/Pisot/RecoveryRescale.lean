import LambertDigits.MultiValue.Model.Pisot.CubeRecovery
import LambertDigits.MultiValue.Model.Pisot.GrowthRescale
import LambertDigits.Normality.Divergence.PisotRecoveryRescale

/-! Exact transport of the proved recovery estimate to the auxiliary
base-two datum, without changing any coefficient or output scale. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence (pisotTruncatedCubeArray pisotTrueCubeArray)
/-- Both recovery directions on the very
    auxiliary datum used for the signed finite arithmetic construction.
    The enlarged local growth constant changes neither series nor scale.
-/
theorem exists_pisotCubeRecovery_rescaled {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (hc2 : c ≤ Real.log 2) {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (J : ℕ) (hJ : 0 < J) :
    let d' := d.withGrowthPower (Real.log 2/c) (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)
    ∃ rate : ℕ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d'.majorantModel.pisotArithmeticSourceSample Y))
        (pisotTruncatedCubeArray d'.majorantModel E β u v w (Real.log 2) J hJ Y θ)
        (pisotTrueCubeArray d'.majorantModel E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d'.dilationNat Y)).card : ℝ) * (d'.wordLengthNat Y : ℝ) * rate Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d'.majorantModel.pisotArithmeticSourceSample Y))
        (pisotTrueCubeArray d'.majorantModel E β u v w J hJ Y θ)
        (pisotTruncatedCubeArray d'.majorantModel E β u v w (Real.log 2) J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d'.dilationNat Y)).card : ℝ) * (d'.wordLengthNat Y : ℝ) * rate Y := by
  dsimp only
  have harr (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      pisotTruncatedCubeArray (d.withGrowthPower (Real.log 2/c)
        (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)).majorantModel E β u v w (Real.log 2) J hJ Y θ =
      pisotTruncatedCubeArray d.majorantModel E β u v w c J hJ Y θ := by
    funext n ek
    unfold pisotTruncatedCubeArray
    apply congrArg (LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val)
    apply congrArg LambertDigits.Pisot.Geometry.torusQuotient
    exact LambertDigits.Normality.Divergence.pisotTruncatedReal_withGrowthPower d.majorantModel hc hc2
      E β u v w Y n ek.1.val ek.2.val
  have htrue (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      pisotTrueCubeArray (d.withGrowthPower (Real.log 2/c)
        (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)).majorantModel E β u v w J hJ Y θ =
      pisotTrueCubeArray d.majorantModel E β u v w J hJ Y θ := rfl
  simpa only [show ∀ Y,
      (d.withGrowthPower (Real.log 2/c) (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)).majorantModel.pisotArithmeticSourceSample Y =
        d.majorantModel.pisotArithmeticSourceSample Y from fun _ => rfl,
    MultiValueData.dilationNat_withGrowthPower, MultiValueData.wordLengthNat_withGrowthPower,
    harr, htrue] using exists_pisotCubeRecovery d hu E hβ hB hρ0 hρ1 hc hcβ hcρ hv w hdecay J hJ

#print axioms exists_pisotCubeRecovery_rescaled
end LambertDigits.MultiValue.Model

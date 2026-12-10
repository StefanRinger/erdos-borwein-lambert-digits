import LambertDigits.MultiValue.Model.Pisot.ArithmeticTail
import LambertDigits.Normality.Divergence.PisotCubeRecovery
import LambertDigits.Pisot.Transfer.CubeMismatch

/-! Actual common-cut cube arrays and both averaged entropy recovery directions. -/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence (PisotCubeIndex pisotTruncatedCubeArray pisotTrueCubeArray
  pisotTruncatedReal pisotTruncationDelta pisotTrueCubeArray_eq)

/-- Both actual averaged cube recovery
    costs are o(Mℓ), from the proved active moments and one common cut.
    No recovery or entropy estimate is assumed.
-/
theorem exists_pisotCubeRecovery {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (J : ℕ) (hJ : 0 < J) :
    ∃ rate : ℕ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d.majorantModel.pisotArithmeticSourceSample Y))
        (pisotTruncatedCubeArray d.majorantModel E β u v w c J hJ Y θ)
        (pisotTrueCubeArray d.majorantModel E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y)).card : ℝ) * (d.wordLengthNat Y : ℝ) * rate Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d.majorantModel.pisotArithmeticSourceSample Y))
        (pisotTrueCubeArray d.majorantModel E β u v w J hJ Y θ)
        (pisotTruncatedCubeArray d.majorantModel E β u v w c J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y)).card : ℝ) * (d.wordLengthNat Y : ℝ) * rate Y := by
  obtain ⟨err,herr0,herr,hbound⟩ :=
    exists_pisotArithmeticTail_bound d hu E hβ hB hρ0 hρ1 hc hcβ hcρ hv w hdecay
  let l1err := fun Y => (q : ℝ) ^ d.tailExponent * err Y
  let rate := fun Y => perturbationEntropyCost (J^q) ((J : ℝ)^d.tailExponent*l1err Y)
  have hl1 : Tendsto l1err atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul ((q : ℝ)^d.tailExponent)
  have hsmall : Tendsto (fun Y => (J : ℝ)^d.tailExponent*l1err Y) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl1.const_mul ((J : ℝ)^d.tailExponent)
  refine ⟨rate,(perturbationEntropyCost_tendsto_zero _).comp hsmall,?_⟩
  filter_upwards [hbound,hsmall.eventually_lt_const (by norm_num : (0 : ℝ)<1/2)]
    with Y hmoment hsmallY
  let S := d.majorantModel.pisotArithmeticSourceSample Y
  let x := fun n : ℕ => fun ek : PisotCubeIndex d.majorantModel Y =>
    pisotTruncatedReal d.majorantModel E β u v w c Y n ek.1.val ek.2.val
  let δ := fun n : ℕ => fun ek : PisotCubeIndex d.majorantModel Y =>
    pisotTruncationDelta d.majorantModel E β u v w c Y n ek.1.val ek.2.val
  have hL1 (ek : PisotCubeIndex d.majorantModel Y) :
      (∑ n ∈ S.s,S.w n*(∑ i : Fin q, |δ n ek i|)^d.tailExponent) ≤ l1err Y := by
    calc
      _ ≤ (q : ℝ)^d.tailExponent * ∑ n ∈ S.s,S.w n*‖δ n ek‖^d.tailExponent := by
        rw [mul_sum]
        apply sum_le_sum
        intro n hn
        calc
          _ ≤ S.w n * ((q : ℝ)*‖δ n ek‖)^d.tailExponent :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sum_nonneg (fun _ _ => abs_nonneg _))
                (coordinateL1_le_dim_norm _) d.tailExponent_pos.le) (S.w_nonneg n hn)
          _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hmoment ek.1.val ek.1.property ek.2.val ek.2.isLt.le)
        (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hh := cube_array_M3 J hJ S x δ d.tailExponent_pos.le d.tailExponent_le_one hL1 hsmallY.le
  have heq (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      (fun n ek => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x n ek+δ n ek))) =
        pisotTrueCubeArray d.majorantModel E β u v w J hJ Y θ := by
    funext n ek
    exact (pisotTrueCubeArray_eq d.majorantModel E β u v w c J hJ Y θ n ek).symm
  dsimp only at hh
  simp only [heq,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] at hh
  exact hh

#print axioms exists_pisotCubeRecovery
end LambertDigits.MultiValue.Model

import LambertDigits.Normality.Divergence.PisotArithmeticTail
import LambertDigits.Pisot.Transfer.CubeMismatch

/-! Actual common-cut cube arrays and both averaged entropy recovery directions. -/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: thm:J (Theorem 7.1), the common truncated real point
    iterated by the actual real matrix operator. -/
def pisotTruncatedReal {a q : ℕ} (d : MStarDataDiv a)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (c : ℝ)
    (Y n e k : ℕ) : Fin q → ℝ :=
  (E ^ k) (bilateralTruncatedPoint β u v (fun j => (E ^ j) w)
    (LambertDigits.Arithmetic.Model.coverIndex e n) (d.wordLengthNat Y + d.pisotPaddingNat c Y)
    (d.pisotPaddingNat c Y))

/-- Paper: thm:J (Theorem 7.1), exactly the retained rows and forward times. -/
abbrev PisotCubeIndex {a : ℕ} (d : MStarDataDiv a) (Y : ℕ) :=
  ↥(LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y)) × Fin (d.wordLengthNat Y)

/-- Paper: thm:J (Theorem 7.1), actual shifted half-open cube labels
    of the common truncated points. -/
def pisotTruncatedCubeArray {a q : ℕ} (d : MStarDataDiv a)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (c : ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : PisotCubeIndex d Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    (pisotTruncatedReal d E β u v w c Y n ek.1.val ek.2.val))

/-- Paper: thm:J (Theorem 7.1), actual shifted cube labels of the full
    bilateral point, with the true forward iterates. -/
def pisotTrueCubeArray {a q : ℕ} (d : MStarDataDiv a)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : PisotCubeIndex d Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    ((E ^ ek.2.val) (bilateralFullPoint β u v (fun j => (E ^ j) w)
      (LambertDigits.Arithmetic.Model.coverIndex ek.1.val n))))

/-- Paper: lem:truncation (Lemma A.12), exact identification of the
    full cube array as the common truncated array plus its real error. -/
theorem pisotTrueCubeArray_eq {a q : ℕ} (d : MStarDataDiv a)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (c : ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : PisotCubeIndex d Y) :
    pisotTrueCubeArray d E β u v w J hJ Y θ n ek =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
        (pisotTruncatedReal d E β u v w c Y n ek.1.val ek.2.val +
          pisotTruncationDelta d E β u v w c Y n ek.1.val ek.2.val)) := by
  apply congrArg (LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val)
  apply congrArg LambertDigits.Pisot.Geometry.torusQuotient
  dsimp only [pisotTruncatedReal, pisotTruncationDelta]
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

/-- Paper: thm:J (Theorem 7.1), both actual averaged cube recovery
    costs are o(Mℓ), from the proved active moments and one common cut.
    No recovery or entropy estimate is assumed. -/
theorem exists_pisotCubeRecovery {a q : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) {β B ρ c : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) (J : ℕ) (hJ : 0 < J) :
    ∃ rate : ℕ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ Y : ℕ in atTop,
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d.pisotArithmeticSourceSample Y))
        (pisotTruncatedCubeArray d E β u v w c J hJ Y θ)
        (pisotTrueCubeArray d E β u v w J hJ Y θ)
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
        ((LambertDigits.Foundations.Entropy.dilations (d.dilationNat Y)).card : ℝ) * (d.wordLengthNat Y : ℝ) * rate Y ∧
      (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit
        (LambertDigits.Foundations.Entropy.samplesMass (d.pisotArithmeticSourceSample Y))
        (pisotTrueCubeArray d E β u v w J hJ Y θ)
        (pisotTruncatedCubeArray d E β u v w c J hJ Y θ)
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
  let S := d.pisotArithmeticSourceSample Y
  let x := fun n : ℕ => fun ek : PisotCubeIndex d Y =>
    pisotTruncatedReal d E β u v w c Y n ek.1.val ek.2.val
  let δ := fun n : ℕ => fun ek : PisotCubeIndex d Y =>
    pisotTruncationDelta d E β u v w c Y n ek.1.val ek.2.val
  have hL1 (ek : PisotCubeIndex d Y) :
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
        pisotTrueCubeArray d E β u v w J hJ Y θ := by
    funext n ek
    exact (pisotTrueCubeArray_eq d E β u v w c J hJ Y θ n ek).symm
  dsimp only at hh
  simp only [heq,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] at hh
  exact hh

#print axioms exists_pisotCubeRecovery
end LambertDigits.Normality.Divergence

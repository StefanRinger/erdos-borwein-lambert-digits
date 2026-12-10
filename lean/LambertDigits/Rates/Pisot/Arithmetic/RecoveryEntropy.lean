import LambertDigits.Rates.Pisot.Arithmetic.RecoveryMoment
import LambertDigits.Pisot.Transfer.CubeMismatch

/-! # Exact optimized common-cut cube arrays and finite M3 recovery

The entropy cost is measured in bits, on the
same actual arithmetic sample in both directions.
-/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Foundations.Entropy
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

abbrev RecoveryCubeIndex (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :=
  ↥(dilations (multiplicativeD d padding Y)) × Fin (multiplicativeEll d padding Y)

/-- The actual retained real point from the common signed reading window. -/
def recoveryTruncatedReal (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ) (Y n e k : ℕ) : Fin q → ℝ :=
  (E^k) (bilateralTruncatedPoint β u v (fun j => (E^j) w)
    (LambertDigits.Arithmetic.Model.coverIndex e n) (multiplicativeLPrime d padding Y)
    (multiplicativeH d padding Y))

/-- The original half-open cube labels of the actual retained points. -/
def recoveryTruncatedCubeArray (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : RecoveryCubeIndex d padding Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    (recoveryTruncatedReal d padding E β u v w Y n ek.1.val ek.2.val))

/-- The original full-orbit labels corresponding to those retained points. -/
def recoveryTrueCubeArray (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : RecoveryCubeIndex d padding Y) : Fin q → Fin J :=
  LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
    ((E^ek.2.val) (bilateralFullPoint β u v (fun j => (E^j) w)
      (LambertDigits.Arithmetic.Model.coverIndex ek.1.val n))))

theorem recoveryTrueCubeArray_eq (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J)
    (n : ℕ) (ek : RecoveryCubeIndex d padding Y) :
    recoveryTrueCubeArray d padding E β u v w J hJ Y θ n ek =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient
        (recoveryTruncatedReal d padding E β u v w Y n ek.1.val ek.2.val +
          recoveryDelta d padding E β u v w Y n ek.1.val ek.2.val)) := by
  apply congrArg (LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val)
  apply congrArg LambertDigits.Pisot.Geometry.torusQuotient
  dsimp only [recoveryTruncatedReal, recoveryDelta]
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

/-- Both finite recovery entropies are bounded
by the exact bit cost of a uniform actual fractional-moment bound. -/
theorem recovery_entropy_le (d : MStarDataDiv a) (padding : ℝ)
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    (β : ℝ) (u : ℕ → ℤ) (v w : Fin q → ℝ)
    (J : ℕ) (hJ : 0 < J) (Y : ℕ) (err : ℝ)
    (hmoment : ∀ e ∈ dilations (multiplicativeD d padding Y), ∀ k : ℕ,
      k ≤ multiplicativeEll d padding Y →
        (∑ n ∈ (recoverySourceSample d padding Y).s,
          (recoverySourceSample d padding Y).w n *
            ‖recoveryDelta d padding E β u v w Y n e k‖ ^ d.tailExponent) ≤ err)
    (hsmall : (J : ℝ)^d.tailExponent * (q : ℝ)^d.tailExponent * err ≤ 1/2) :
    (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
      (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
      (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      ((dilations (multiplicativeD d padding Y)).card : ℝ) *
        (multiplicativeEll d padding Y : ℝ) *
        perturbationEntropyCost (J^q) ((J : ℝ)^d.tailExponent * (q : ℝ)^d.tailExponent * err) ∧
    (∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
      (recoveryTrueCubeArray d padding E β u v w J hJ Y θ)
      (recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      ((dilations (multiplicativeD d padding Y)).card : ℝ) *
        (multiplicativeEll d padding Y : ℝ) *
        perturbationEntropyCost (J^q) ((J : ℝ)^d.tailExponent * (q : ℝ)^d.tailExponent * err) := by
  let S := recoverySourceSample d padding Y
  let x := fun n : ℕ => fun ek : RecoveryCubeIndex d padding Y =>
    recoveryTruncatedReal d padding E β u v w Y n ek.1.val ek.2.val
  let δ := fun n : ℕ => fun ek : RecoveryCubeIndex d padding Y =>
    recoveryDelta d padding E β u v w Y n ek.1.val ek.2.val
  have hL1 (ek : RecoveryCubeIndex d padding Y) :
      (∑ n ∈ S.s,S.w n*(∑ i : Fin q, |δ n ek i|)^d.tailExponent) ≤
        (q : ℝ)^d.tailExponent * err := by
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
  have hs : (J : ℝ)^d.tailExponent * ((q : ℝ)^d.tailExponent * err) ≤ 1/2 := by
    simpa only [mul_assoc] using hsmall
  have hh := cube_array_M3 J hJ S x δ d.tailExponent_pos.le d.tailExponent_le_one hL1 hs
  have heq (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      (fun n ek => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x n ek+δ n ek))) =
        recoveryTrueCubeArray d padding E β u v w J hJ Y θ := by
    funext n ek
    exact (recoveryTrueCubeArray_eq d padding E β u v w J hJ Y θ n ek).symm
  have hx (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      (fun n ek => LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x n ek))) =
        recoveryTruncatedCubeArray d padding E β u v w J hJ Y θ := rfl
  dsimp only at hh
  simpa only [heq,hx,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,
    mul_assoc, S] using hh

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.recovery_entropy_le

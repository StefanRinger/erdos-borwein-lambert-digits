import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.BilateralTruncation
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationClass

/-! # The original integer-lattice identity for the actual general Pisot point -/

noncomputable section
open Filter LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Matrix Topology
namespace LambertDigits.Pisot.Transfer

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

theorem spectral_integerEquiv_eigen (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (x : Fin q → ℝ) :
    integerMatrixEquiv A hA.det_ne_zero (D.expandingProjection x) =
      β • D.expandingProjection x := by
  rw [integerMatrixEquiv_apply]
  exact D.projection_eigen x

theorem matrix_fullPoint_quotient (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℕ → ℤ) {α : ℝ}
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) α) (m : ℕ) :
    matrixOrbit A (torusQuotient (α • expandingPart A β v)) m =
      torusQuotient (bilateralFullPoint β u (expandingPart A β v)
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
          (D.stableProjection (intVectorCast v))) m) := by
  rw [D.expandingPart_eq hA.1 v]
  have hb := beta_bilateral_identity_of_hasSum A hA.det_ne_zero
    D.expandingProjection D.stableProjection D.projections_add u v
    (lt_trans zero_lt_one hA.1).ne' (spectral_integerEquiv_eigen hA D _) hs m
  change torusQuotient _ = torusQuotient _ at hb
  unfold matrixOrbit
  rw [integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero]
  rw [hb]
  apply congrArg torusQuotient
  unfold bilateralFullPoint bilateralForwardScalar
  rw [(summable_bilateralForwardScalar_of_hasSum
    (lt_trans zero_lt_one hA.1).ne' u hs m).tsum_smul_const]

theorem matrix_commonTruncation_M1 (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℕ → ℤ) {α : ℝ}
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) α)
    (m L H k : ℕ) :
    (integerTorusEndomorphism A)^[k]
      (matrixOrbit A (torusQuotient (α • expandingPart A β v)) m) =
      torusQuotient
        ((integerMatrixEquiv A hA.det_ne_zero ^ k)
          (bilateralTruncatedPoint β u (expandingPart A β v)
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
              (D.stableProjection (intVectorCast v))) m L H) +
         (integerMatrixEquiv A hA.det_ne_zero ^ k)
          (bilateralTruncationError β u (expandingPart A β v)
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
              (D.stableProjection (intVectorCast v))) m L H)) := by
  rw [matrix_fullPoint_quotient hA D v u hs m,
    integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero]
  apply congrArg torusQuotient
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

theorem matrix_bilateral_identity_mstar (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ)
    {a : ℕ} {u : ℕ → ℤ} (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) (m : ℕ) :
    matrixOrbit A (matrixSeriesPoint A β v u) m =
      torusQuotient (bilateralFullPoint β u (expandingPart A β v)
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
          (D.stableProjection (intVectorCast v))) m) :=
  matrix_fullPoint_quotient hA D v u (hasSum_betaSeries_mstar hA.1 hu) m

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.matrix_commonTruncation_M1
#print axioms LambertDigits.Pisot.Transfer.matrix_bilateral_identity_mstar

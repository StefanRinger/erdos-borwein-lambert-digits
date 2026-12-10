import LambertDigits.Pisot.Transfer.GeneralProjection

/-! # Concrete common-cut constants from the actual Pisot matrix -/

noncomputable section
open LambertDigits.Averages.MatrixCore
namespace LambertDigits.Pisot.Transfer

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

def matrixCutRate (D : PisotSpectralData A β) : ℝ :=
  min (Real.log β) (-Real.log D.rho)

theorem matrixCutRate_pos (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) :
    0 < matrixCutRate D := by
  apply lt_min (Real.log_pos hA.1)
  exact neg_pos.mpr (Real.log_neg D.rho_pos D.rho_lt_one)

theorem matrixCutRate_le_expanding (D : PisotSpectralData A β) :
    matrixCutRate D ≤ Real.log β := min_le_left _ _

theorem matrixCutRate_le_contracting (D : PisotSpectralData A β) :
    matrixCutRate D ≤ -Real.log D.rho := min_le_right _ _

def matrixStableBound (D : PisotSpectralData A β) (v : Fin q → ℤ) : ℝ :=
  D.bound * ‖intVectorCast v‖

theorem matrixStableBound_nonneg (D : PisotSpectralData A β) (v : Fin q → ℤ) :
    0 ≤ matrixStableBound D v := mul_nonneg D.bound_nonneg (norm_nonneg _)

theorem matrixStableBound_decay (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ) (j : ℕ) :
    ‖(integerMatrixEquiv A hA.det_ne_zero ^ j)
      (D.stableProjection (intVectorCast v))‖ ≤ matrixStableBound D v * D.rho ^ j := by
  rw [← realMatrixOrbit_eq_integerEquiv]
  have h := D.stableProjection_decay (intVectorCast v) j
  simpa only [matrixStableBound, mul_assoc, mul_left_comm, mul_comm] using h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.matrixCutRate_pos
#print axioms LambertDigits.Pisot.Transfer.matrixStableBound_decay

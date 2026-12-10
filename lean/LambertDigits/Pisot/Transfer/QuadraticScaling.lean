import LambertDigits.Pisot.Transfer.QuadraticRecurrence
import LambertDigits.Pisot.Transfer.TorusImages

/-!
# Removing the quadratic factor through an actual integer torus map

The matrix is 2 Phi - k I in the manuscript's companion coordinates.
Its determinant is minus the discriminant, and its action on (1,beta)
is multiplication by sqrt(discriminant). Thus no invariance under an
arbitrary real scalar is assumed.
-/

noncomputable section
open scoped Matrix

namespace LambertDigits.Pisot.Transfer

def quadraticScaleMatrix (k ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-k, 2; -2 * ε, k]

theorem quadraticScaleMatrix_det (k ε : ℤ) :
    (quadraticScaleMatrix k ε).det = 4 * ε - k ^ 2 := by
  simp only [quadraticScaleMatrix, Matrix.det_fin_two]
  simp
  ring

theorem quadraticScaleMatrix_det_ne_zero {k ε : ℤ} (h : QuadraticParameters k ε) :
    (quadraticScaleMatrix k ε).det ≠ 0 := by
  rw [quadraticScaleMatrix_det]
  intro hz
  have hzR : (4 : ℝ) * (ε : ℝ) - (k : ℝ) ^ 2 = 0 := by exact_mod_cast hz
  have hd := five_le_quadraticDiscriminant h
  dsimp only [quadraticDiscriminant] at hd
  linarith

theorem quadraticScaleMatrix_powerVector {k ε : ℤ} (h : QuadraticParameters k ε) :
    (quadraticScaleMatrix k ε).map (Int.castRingHom ℝ) *ᵥ
        LambertDigits.Pisot.Geometry.powerVector 2 (quadraticBeta k ε) =
      Real.sqrt (quadraticDiscriminant k ε) •
        LambertDigits.Pisot.Geometry.powerVector 2 (quadraticBeta k ε) := by
  have hroot := quadraticBeta_root h
  have hγ : Real.sqrt (quadraticDiscriminant k ε) =
      2 * quadraticBeta k ε - (k : ℝ) := by
    have hg := quadraticBeta_gap (k := k) (ε := ε)
    linarith
  rw [hγ]
  ext i
  fin_cases i <;>
    simp [quadraticScaleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      LambertDigits.Pisot.Geometry.powerVector, Pi.smul_apply, smul_eq_mul] <;> nlinarith

theorem haarGeneric_quadratic_scale {k ε : ℤ} (h : QuadraticParameters k ε)
    (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k ε) t 2)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (quadraticBeta k ε)
      (Real.sqrt (quadraticDiscriminant k ε) * t) 2) :=
  haarGeneric_torusPowerOrbit_mul (quadraticScaleMatrix k ε)
    (quadraticScaleMatrix_det_ne_zero h) (quadraticBeta k ε)
    (Real.sqrt (quadraticDiscriminant k ε)) (quadraticScaleMatrix_powerVector h) t ht

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.quadraticScaleMatrix_det_ne_zero
#print axioms LambertDigits.Pisot.Transfer.quadraticScaleMatrix_powerVector
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_quadratic_scale

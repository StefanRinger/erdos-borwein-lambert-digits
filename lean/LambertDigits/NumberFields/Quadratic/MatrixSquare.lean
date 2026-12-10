import LambertDigits.NumberFields.Quadratic.MatrixPowers
import LambertDigits.Pisot.Transfer.ProjectionPowers
import LambertDigits.Pisot.Transfer.QuadraticRecurrence

/-!
# The original quadratic matrix and trace vector

The square matrix acts on the original two coordinates and on the same
integer vector `(2,k)`.  The expanding projection is calculated from the
two actual eigenlines, before the passage to the torus.
-/

noncomputable section

open Filter
open scoped Topology Matrix

namespace LambertDigits.NumberFields.Quadratic

def quadraticPhi (k ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -ε, k]

def quadraticTrace (k : ℤ) : Fin 2 → ℤ := ![2, k]

theorem quadraticPhi_charpoly (k ε : ℤ) :
    (quadraticPhi k ε).charpoly = LambertDigits.Pisot.Transfer.quadraticPolynomial k ε := by
  simp [Matrix.charpoly_fin_two, quadraticPhi, Matrix.trace_fin_two,
    Matrix.det_fin_two, LambertDigits.Pisot.Transfer.quadraticPolynomial]

theorem quadraticPhi_det (k ε : ℤ) : (quadraticPhi k ε).det = ε := by
  simp [quadraticPhi, Matrix.det_fin_two]

theorem quadraticTrace_ne_zero (k : ℤ) : quadraticTrace k ≠ 0 := by
  intro hz
  have := congrFun hz (0 : Fin 2)
  norm_num [quadraticTrace] at this

theorem quadraticPhi_isPisot {k ε : ℤ} (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) :
    LambertDigits.Pisot.Transfer.IsPisotMatrix (quadraticPhi k ε) (LambertDigits.Pisot.Transfer.quadraticBeta k ε) := by
  apply isPisotMatrix_of_real_root_degree (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot h)
    (LambertDigits.Pisot.Transfer.quadraticBeta_degree h)
  rw [quadraticPhi_charpoly]
  simpa [LambertDigits.Pisot.Transfer.quadraticPolynomial] using LambertDigits.Pisot.Transfer.quadraticBeta_root h

theorem quadraticPhi_sq_isPisot {k ε : ℤ} (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) :
    LambertDigits.Pisot.Transfer.IsPisotMatrix (quadraticPhi k ε ^ 2)
      (LambertDigits.Pisot.Transfer.quadraticBeta k ε ^ 2) :=
  isPisotMatrix_pow_of_degree (quadraticPhi_isPisot h) 2
    (LambertDigits.Pisot.Transfer.quadraticBeta_sq_isPisot h) (LambertDigits.Pisot.Transfer.quadraticBeta_sq_degree h)

/-- Both roots act on their genuine power eigenvectors in the original
companion coordinates. -/
theorem quadraticPhi_mulVec_powerVector {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) :
    (quadraticPhi k ε).map (Int.castRingHom ℝ) *ᵥ LambertDigits.Pisot.Geometry.powerVector 2 β =
      β • LambertDigits.Pisot.Geometry.powerVector 2 β := by
  ext i
  fin_cases i <;>
    simp [quadraticPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      LambertDigits.Pisot.Geometry.powerVector, Pi.smul_apply, smul_eq_mul] <;> nlinarith

theorem quadraticTrace_real_decomposition (k : ℤ) (β : ℝ) :
    (fun i => (quadraticTrace k i : ℝ)) =
      LambertDigits.Pisot.Geometry.powerVector 2 β + LambertDigits.Pisot.Geometry.powerVector 2 ((k : ℝ) - β) := by
  ext i
  fin_cases i <;> simp [quadraticTrace, LambertDigits.Pisot.Geometry.powerVector] <;> ring

theorem quadraticPhi_pow_trace {k ε : ℤ} {β : ℝ}
    (hroot : β ^ 2 - (k : ℝ) * β + (ε : ℝ) = 0) (n : ℕ) :
    (quadraticPhi k ε).map (Int.castRingHom ℝ) ^ n *ᵥ
        (fun i => (quadraticTrace k i : ℝ)) =
      β ^ n • LambertDigits.Pisot.Geometry.powerVector 2 β +
        ((k : ℝ) - β) ^ n • LambertDigits.Pisot.Geometry.powerVector 2 ((k : ℝ) - β) := by
  induction n with
  | zero =>
      simpa only [pow_zero, Matrix.one_mulVec, one_smul] using
        quadraticTrace_real_decomposition k β
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul,
        quadraticPhi_mulVec_powerVector hroot,
        quadraticPhi_mulVec_powerVector (LambertDigits.Pisot.Transfer.quadratic_conjugate_root hroot),
        smul_smul, smul_smul, pow_succ, pow_succ]

theorem quadraticPhi_normalized_trace_tendsto {k ε : ℤ}
    (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) :
    Tendsto (fun n : ℕ => (LambertDigits.Pisot.Transfer.quadraticBeta k ε ^ n)⁻¹ •
      ((quadraticPhi k ε).map (Int.castRingHom ℝ) ^ n *ᵥ
        (fun i => (quadraticTrace k i : ℝ)))) atTop
      (𝓝 (LambertDigits.Pisot.Geometry.powerVector 2 (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) := by
  let β := LambertDigits.Pisot.Transfer.quadraticBeta k ε
  have hβ : 1 < β := LambertDigits.Pisot.Transfer.one_lt_quadraticBeta h
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hinv : Tendsto (fun n : ℕ => (β ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
        ((inv_lt_one₀ hβ0).mpr hβ)
  have hconj : Tendsto (fun n : ℕ => ((k : ℝ) - β) ^ n) atTop
      (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (LambertDigits.Pisot.Transfer.quadratic_conjugate_abs_lt_one hβ
        (LambertDigits.Pisot.Transfer.quadraticParameters_sign h) (LambertDigits.Pisot.Transfer.quadraticBeta_root h))
  have hstable := hinv.smul (hconj.smul
    (tendsto_const_nhds (x := LambertDigits.Pisot.Geometry.powerVector 2 ((k : ℝ) - β))))
  have hlim : Tendsto (fun n : ℕ =>
      LambertDigits.Pisot.Geometry.powerVector 2 β + (β ^ n)⁻¹ •
        (((k : ℝ) - β) ^ n • LambertDigits.Pisot.Geometry.powerVector 2 ((k : ℝ) - β))) atTop
      (𝓝 (LambertDigits.Pisot.Geometry.powerVector 2 β)) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := LambertDigits.Pisot.Geometry.powerVector 2 β)).add hstable
  apply hlim.congr'
  filter_upwards [] with n
  symm
  calc
    _ = (β ^ n)⁻¹ • (β ^ n • LambertDigits.Pisot.Geometry.powerVector 2 β +
        ((k : ℝ) - β) ^ n • LambertDigits.Pisot.Geometry.powerVector 2 ((k : ℝ) - β)) :=
      congrArg (fun y : Fin 2 → ℝ => (β ^ n)⁻¹ • y)
        (quadraticPhi_pow_trace (LambertDigits.Pisot.Transfer.quadraticBeta_root h) n)
    _ = _ := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'), one_smul]

theorem expandingPart_quadraticTrace {k ε : ℤ}
    (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) :
    LambertDigits.Pisot.Transfer.expandingPart (quadraticPhi k ε) (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (quadraticTrace k) = LambertDigits.Pisot.Geometry.powerVector 2 (LambertDigits.Pisot.Transfer.quadraticBeta k ε) :=
  (quadraticPhi_normalized_trace_tendsto h).limUnder_eq

theorem expandingPart_quadraticTrace_sq {k ε : ℤ}
    (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) :
    LambertDigits.Pisot.Transfer.expandingPart (quadraticPhi k ε ^ 2) (LambertDigits.Pisot.Transfer.quadraticBeta k ε ^ 2)
      (quadraticTrace k) = LambertDigits.Pisot.Geometry.powerVector 2 (LambertDigits.Pisot.Transfer.quadraticBeta k ε) := by
  rw [LambertDigits.Pisot.Transfer.expandingPart_sq (quadraticPhi_isPisot h),
    expandingPart_quadraticTrace h]

/-- The matrix orbit gives exactly the two consecutive original beta powers,
even when genericity was obtained first for the square matrix. -/
theorem matrixOrbit_quadratic_powerPoint {k ε : ℤ}
    (h : LambertDigits.Pisot.Transfer.QuadraticParameters k ε) (t : ℝ) :
    LambertDigits.Pisot.Transfer.matrixOrbit (quadraticPhi k ε)
      (LambertDigits.Pisot.Geometry.torusQuotient (t • LambertDigits.Pisot.Geometry.powerVector 2 (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) =
      LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε) t 2 := by
  let β := LambertDigits.Pisot.Transfer.quadraticBeta k ε
  have he : LambertDigits.Pisot.Transfer.realMatrixMap (quadraticPhi k ε) (t • LambertDigits.Pisot.Geometry.powerVector 2 β) =
      β • (t • LambertDigits.Pisot.Geometry.powerVector 2 β) := by
    rw [map_smul]
    change t • ((quadraticPhi k ε).map (Int.castRingHom ℝ) *ᵥ
      LambertDigits.Pisot.Geometry.powerVector 2 β) = _
    rw [quadraticPhi_mulVec_powerVector (LambertDigits.Pisot.Transfer.quadraticBeta_root h)]
    exact smul_comm _ _ _
  funext n
  rw [LambertDigits.Pisot.Transfer.matrixOrbit, LambertDigits.Pisot.Transfer.torus_iterate_eq_realMatrixOrbit,
    LambertDigits.Pisot.Transfer.realMatrixOrbit_eigen _ β _ he n]
  ext i
  change (((β ^ n * (t * β ^ i.val)) : ℝ) : UnitAddCircle) =
    (((β ^ (n + i.val) * t) : ℝ) : UnitAddCircle)
  congr 1
  rw [pow_add]
  ring

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.quadraticPhi_isPisot
#print axioms LambertDigits.NumberFields.Quadratic.quadraticPhi_sq_isPisot
#print axioms LambertDigits.NumberFields.Quadratic.quadraticPhi_normalized_trace_tendsto
#print axioms LambertDigits.NumberFields.Quadratic.expandingPart_quadraticTrace
#print axioms LambertDigits.NumberFields.Quadratic.expandingPart_quadraticTrace_sq
#print axioms LambertDigits.NumberFields.Quadratic.matrixOrbit_quadratic_powerPoint

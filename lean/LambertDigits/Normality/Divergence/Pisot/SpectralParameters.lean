import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.Basis

noncomputable section
open LambertDigits.Averages.MatrixCore
namespace LambertDigits.Normality.Divergence.Pisot
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- Paper: thm:J (Theorem 7.1), an admissible common grid for the integral matrix. -/
theorem exists_admissible_grid (A : Matrix (Fin q) (Fin q) ℤ) :
    ∃ (J : ℕ) (hJ : 0 < J), LambertDigits.Pisot.Transfer.admissibleGrid A J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt
    (max 1 (4 * (1 + LambertDigits.Pisot.Geometry.integerMatrixMaxRowMass A)))
  have hJ1 : (1 : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  refine ⟨J, by exact_mod_cast hJ0, ?_⟩
  unfold LambertDigits.Pisot.Transfer.admissibleGrid
  apply (div_lt_iff₀ hJ0).mpr
  have hm := lt_of_le_of_lt (le_max_right _ _) hJ
  linarith

/-- Paper: thm:J (Theorem 7.1), choosing an admissible stable rate at least one half. -/
def stableRate (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) : ℝ := max D.rho (1 / 2)

/-- Paper: thm:J (Theorem 7.1), the chosen stable rate is positive. -/
theorem stableRate_pos (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) : 0 < stableRate D :=
  lt_of_lt_of_le D.rho_pos (le_max_left _ _)

/-- Paper: thm:J (Theorem 7.1), the chosen stable rate still contracts. -/
theorem stableRate_lt_one (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) : stableRate D < 1 :=
  max_lt_iff.mpr ⟨D.rho_lt_one, by norm_num⟩

/-- Paper: thm:J (Theorem 7.1), the literal minimum of expanding and contracting rates. -/
def commonCutRate (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) : ℝ :=
  min (Real.log β) (-Real.log (stableRate D))

/-- Paper: thm:J (Theorem 7.1), positivity of the common spectral cut. -/
theorem commonCutRate_pos (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β)
    (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) : 0 < commonCutRate D := by
  exact lt_min (Real.log_pos hA.1)
    (neg_pos.mpr (Real.log_neg (stableRate_pos D) (stableRate_lt_one D)))

/-- Paper: thm:J (Theorem 7.1), the common cut is admissible in the expanding direction. -/
theorem commonCutRate_le_expanding (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) :
    commonCutRate D ≤ Real.log β := min_le_left _ _

/-- Paper: thm:J (Theorem 7.1), the same common cut is admissible in the contracting direction. -/
theorem commonCutRate_le_contracting (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) :
    commonCutRate D ≤ -Real.log (stableRate D) := min_le_right _ _

/-- Paper: thm:J (Theorem 7.1), the chosen stable rate permits the exact auxiliary base-two parameter. -/
theorem commonCutRate_le_log_two (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) :
    commonCutRate D ≤ Real.log 2 := by
  have hh : Real.log (1 / 2 : ℝ) ≤ Real.log (stableRate D) :=
    Real.log_le_log (by norm_num) (le_max_right _ _)
  have hi : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  exact (commonCutRate_le_contracting D).trans (by linarith)

/-- Paper: thm:J (Theorem 7.1), the unchanged stable projection has a concrete norm constant. -/
def stableNormBound (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) (v : Fin q → ℤ) : ℝ :=
  D.bound * ‖intVectorCast v‖

/-- Paper: thm:J (Theorem 7.1), nonnegativity of the stable norm constant. -/
theorem stableNormBound_nonneg (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) (v : Fin q → ℤ) :
    0 ≤ stableNormBound D v := mul_nonneg D.bound_nonneg (norm_nonneg _)

/-- Paper: thm:J (Theorem 7.1), the actual stable matrix iterates obey the chosen common rate. -/
theorem stableNormBound_decay (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β)
    (D : LambertDigits.Pisot.Transfer.PisotSpectralData A β) (v : Fin q → ℤ) (j : ℕ) :
    ‖(integerMatrixEquiv A hA.det_ne_zero ^ j)
      (D.stableProjection (intVectorCast v))‖ ≤ stableNormBound D v * stableRate D ^ j := by
  rw [← LambertDigits.Pisot.Transfer.realMatrixOrbit_eq_integerEquiv]
  have h := D.stableProjection_decay (intVectorCast v) j
  have h' : ‖LambertDigits.Pisot.Transfer.realMatrixOrbit A (D.stableProjection (intVectorCast v)) j‖ ≤
      stableNormBound D v * D.rho ^ j := by
    simpa only [stableNormBound, mul_assoc, mul_left_comm, mul_comm] using h
  exact h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ D.rho_pos.le (le_max_left _ _) j) (stableNormBound_nonneg D v))

#check @exists_admissible_grid
#print axioms exists_admissible_grid
#check @stableRate
#print axioms stableRate
#check @stableRate_pos
#print axioms stableRate_pos
#check @stableRate_lt_one
#print axioms stableRate_lt_one
#check @commonCutRate
#print axioms commonCutRate
#check @commonCutRate_pos
#print axioms commonCutRate_pos
#check @commonCutRate_le_expanding
#print axioms commonCutRate_le_expanding
#check @commonCutRate_le_contracting
#print axioms commonCutRate_le_contracting
#check @commonCutRate_le_log_two
#print axioms commonCutRate_le_log_two
#check @stableNormBound
#print axioms stableNormBound
#check @stableNormBound_nonneg
#print axioms stableNormBound_nonneg
#check @stableNormBound_decay
#print axioms stableNormBound_decay
end LambertDigits.Normality.Divergence.Pisot

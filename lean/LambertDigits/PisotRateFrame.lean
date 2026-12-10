import LambertDigits.Rates.Pisot.MatrixSelectionRate

/-! # The quantitative frame for the actual Pisot matrix series

These declarations discharge every arithmetic, spectral and entropy input of
the quantitative Pisot frame. They assert the asymptotic quantitative frame;
the effective common threshold and final word/torus discrepancy are
separate later statements.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence MeasureTheory
open scoped Classical Topology
namespace LambertDigits

/-- Optimized parameters:
the actual mean integrated cube deficit is bounded by the stated budget.
No Q1--Q5, finite-type, spectral or entropy hypothesis remains. -/
theorem quantitative_pisot_matrix_frame {a q : ℕ}
    (d : MStarDataDiv a) (hq : 2≤q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q→ℤ) (hv : v≠0) (J : ℕ) (hJ : 0<J) (hgrid : admissibleGrid A J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,
      LambertDigits.Rates.Pisot.matrixIntegratedDeficit d hA v J hJ Y≤
        C*LambertDigits.Rates.budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) :=
  LambertDigits.Rates.Pisot.matrix_integrated_deficit_rate d hq hA v hv J hJ hgrid

/-- The selected actual scale lies
within the prescribed relative window and has the claimed entropy.
The matrix-series point is the original one from the formalization. -/
theorem quantitative_pisot_matrix_good_scale {a q : ℕ}
    (d : MStarDataDiv a) (hq : 2≤q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q→ℤ) (hv : v≠0) (J : ℕ) (hJ : 0<J) (hgrid : admissibleGrid A J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ theta : ℝ,
      0<theta→theta≤1/6→2/theta≤(Y:ℝ)→
      ∃ V : ℝ,(Y:ℝ)≤V ∧ V≤(1+theta)*(Y:ℝ) ∧
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
          3*LambertDigits.Rates.Arithmetic.ell d Y*(C*LambertDigits.Rates.budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta≤
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ (matrixSeriesPoint A β v d.coeff)) (LambertDigits.Rates.Arithmetic.ell d Y) V :=
  LambertDigits.Rates.Pisot.matrix_near_scale_entropy_rate d hq hA v hv J hJ hgrid

end LambertDigits
#print axioms LambertDigits.quantitative_pisot_matrix_frame
#print axioms LambertDigits.quantitative_pisot_matrix_good_scale

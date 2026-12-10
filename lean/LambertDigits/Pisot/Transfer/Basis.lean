import LambertDigits.Foundations.Canonical.Pisot_Geometry.Endpoints
import LambertDigits.Pisot.Geometry.CubeMass
import LambertDigits.Pisot.Geometry.CubeAlphabet
import LambertDigits.Pisot.Geometry.LatticeCarries
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkAssembly
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Literal torus data for Section

The matrix in Theorem is arbitrary: it is not restricted to a companion
matrix. The expanding component is specified by the canonical normalized
forward limit. Its identification with the spectral projection is a separate
linear algebra obligation, never an arithmetic genericity assumption.
The cube measure, symbols and nonempty alphabet come from the torus geometry modules.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace LambertDigits.Pisot.Transfer

def IsPisotMatrix {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) : Prop :=
  1 < β ∧ Irreducible A.charpoly ∧
    Polynomial.aeval (β : ℂ) A.charpoly = 0 ∧
    ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z ≠ (β : ℂ) → ‖z‖ < 1

/-- The canonical expanding component `P_u v`, expressed as its normalized
forward limit. The existence/identification theorem is not built into this definition. -/
def expandingPart {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (v : Fin q → ℤ) : Fin q → ℝ :=
  Filter.limUnder atTop (fun n : ℕ =>
    (β ^ n)⁻¹ • ((A.map (Int.castRingHom ℝ)) ^ n *ᵥ (fun i => (v i : ℝ))))

def matrixOrbit {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x : UnitAddTorus (Fin q)) : ℕ → UnitAddTorus (Fin q) :=
  fun n => (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x

def matrixSeriesPoint {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (v : Fin q → ℤ) (u : ℕ → ℤ) : UnitAddTorus (Fin q) :=
  LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries β u • expandingPart A β v)

def powerPoint (β t : ℝ) : UnitAddTorus (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  fun i => ((β ^ i.val * t : ℝ) : UnitAddCircle)

theorem matrixOrbit_powerPoint {β : ℝ} (hβ : IsIntegral ℤ β) (t : ℝ) :
    matrixOrbit (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) (powerPoint β t) =
      LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β) := by
  funext n
  exact LambertDigits.Pisot.Geometry.CompanionOrbit hβ t n

def admissibleGrid {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) : Prop :=
  (1 + LambertDigits.Pisot.Geometry.integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4

/-- Exact normalized dyadic entropy premise of Lemma, in bits.
-/
def CubeFullEntropy {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (x : UnitAddTorus (Fin q)) (J : ℕ) (hJ : 0 < J) : Prop :=
  ∀ r : ℕ, 1 ≤ r → Real.logb 2 β ≤
    Filter.liminf (fun Y : ℝ =>
      (∫ θ, LambertDigits.Foundations.Entropy.empiricalNamesEntropy
        (LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x θ) r Y
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) / (r : ℝ)) atTop

/-- A full instance of the already proved measurable frame, retaining the
actual symbols, actual alphabet, actual parameter measure and entropy rate.
Constructing this certificate is a substantive open paper obligation. -/
def HasCubeFrame {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (x : UnitAddTorus (Fin q)) : Prop :=
  ∃ (J : ℕ) (hJ : 0 < J), admissibleGrid A J ∧
    ∃ F : LambertDigits.Foundations.Entropy.FrameworkData (LambertDigits.Pisot.Geometry.CubeTheta q J),
      F.a = LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x ∧
      F.alphabet = LambertDigits.Pisot.Geometry.cubeFrameAlphabet A J hJ ∧
      F.h = Real.logb 2 β ∧
      F.MeasurableAssumptions (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) Set.univ

/-- The entropy frame is used directly, with its genuine probability space. -/
theorem cubeFullEntropy_of_frame {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} {x : UnitAddTorus (Fin q)} (h : HasCubeFrame A β x) :
    ∃ (J : ℕ) (hJ : 0 < J), admissibleGrid A J ∧ CubeFullEntropy A β x J hJ := by
  obtain ⟨J, hJ, hgrid, F, ha, _hA, hh, hF⟩ := h
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  have hcon := LambertDigits.Foundations.Entropy.prop_frame_measurable
    (LambertDigits.Pisot.Geometry.CubeTheta q J) (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) F Set.univ hF
  refine ⟨J, hJ, hgrid, ?_⟩
  intro r hr
  have hresult := hcon r hr
  simpa only [LambertDigits.Foundations.Entropy.FrameworkData.H, ha, hh,
    LambertDigits.Foundations.Entropy.FrameworkData.scalesFilter, Filter.principal_univ, inf_top_eq] using hresult

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.matrixOrbit_powerPoint
#print axioms LambertDigits.Pisot.Transfer.cubeFullEntropy_of_frame

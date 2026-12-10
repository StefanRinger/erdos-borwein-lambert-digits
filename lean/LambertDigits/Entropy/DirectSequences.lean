import LambertDigits.Entropy.Closure
import LambertDigits.Entropy.TargetTheorems
import LambertDigits.Entropy.Deficit

/-! # The two applications and an assembly test without a literature assumption -/

namespace LambertDigits.Entropy

/-- Lemma, with an unchanged mathematical statement and
without a maximal-entropy parameter.
-/
theorem lemma_9_2_i_torus
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (x : UnitAddTorus (Fin q))
    (J : ℕ) (hJ : 0 < J) (hfull : LambertDigits.Pisot.Transfer.CubeFullEntropy A β x J hJ) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A x) :=
  lemma92_i_torus_direct mme_flat hA x J hJ hfull

/-- The natural-scale formulation without a maximal-entropy parameter. -/
theorem haarGeneric_of_cubeFrameOnNat
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hframe : LambertDigits.Pisot.Transfer.HasCubeFrameOnNat A β x) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A x) :=
  haar_generic_of_cube_frame_on_nat_direct mme_flat hA hframe

/-- The requested short assembly test: after the direct entropy
conclusion, the existing framework endpoint needs no literature parameter. -/
theorem haarGeneric_of_cubeFrame
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hframe : LambertDigits.Pisot.Transfer.HasCubeFrame A β x) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A x) := by
  obtain ⟨J, hJ, _hg, he⟩ := LambertDigits.Pisot.Transfer.cubeFullEntropy_of_frame hframe
  exact lemma_9_2_i_torus hA x J hJ he

/-- A bounded additive entropy deficit in bits is also allowed. -/
theorem mme_flat_with_deficit : mmeFlatWithDeficit :=
  mme_flat_with_deficit_of_mme_flat mme_flat

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.lemma_9_2_i_torus
#print axioms LambertDigits.Entropy.haarGeneric_of_cubeFrameOnNat
#print axioms LambertDigits.Entropy.haarGeneric_of_cubeFrame
#print axioms LambertDigits.Entropy.mme_flat_with_deficit

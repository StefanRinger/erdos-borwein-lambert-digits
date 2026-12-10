import LambertDigits.Pisot.Transfer.EntropyLimitingRate
import LambertDigits.Pisot.Transfer.CubeMassEntropy

/-!
# The averaged entropy-rate argument for the actual torus cubes

This adapter supplies all measurability, domination and subadditivity
proofs from the concrete cube partitions to the analytic Fekete argument.
It does not assume that a maximum-entropy measure is Haar.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem invariant_cube_entropy_bound_eq {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    {h κ : ℝ}
    (hlower : ∀ r : ℕ, 1 ≤ r → h ≤ averagedCubeBlockEntropy A J hJ ν r / (r : ℝ))
    (hκ : κ ≤ h)
    (hrate : ∀ θ : LambertDigits.Pisot.Geometry.CubeTheta q J,
      (cubeBlockEntropy_subadditive A J hJ ν hν θ).lim ≤ κ) : κ = h := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  apply entropy_bound_eq_of_averaged_blocks (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J)
    (cubeBlockEntropy A J hJ ν) (cubeBlockEntropy_subadditive A J hJ ν hν)
    (measurable_cubeBlockEntropy A J hJ ν)
    (C := (q : ℝ) * Real.logb 2 J)
  · exact mul_nonneg (Nat.cast_nonneg q)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ J from hJ)))
  · intro θ r
    exact ⟨cubeBlockEntropy_nonneg A J hJ ν θ r,
      by simpa only [mul_comm] using cubeBlockEntropy_le A J hJ ν θ r⟩
  · exact hlower
  · exact hκ
  · exact hrate

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.invariant_cube_entropy_bound_eq

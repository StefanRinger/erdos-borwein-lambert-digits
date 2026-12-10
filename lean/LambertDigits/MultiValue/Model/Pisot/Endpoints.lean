import LambertDigits.MultiValue.Model.Pisot.CubeFrame
import LambertDigits.Entropy.DirectSequences
import LambertDigits.Pisot.Transfer.TracePoint
import LambertDigits.Pisot.Transfer.SeriesIdentification
import LambertDigits.Pisot.Parry.Endpoints

/-! # Pisot matrices and full greedy expansions for the multivalue class -/

noncomputable section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model

/-- Every irreducible integral Pisot matrix
of degree at least two, with arbitrary nonzero integral seed vector.
-/
theorem theoremJ
    (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    {rank : ℕ} (a : Fin rank → ℕ) (u : ℕ → ℤ) (hu : IsMultiValue a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Transfer.matrixOrbit A (LambertDigits.Pisot.Transfer.matrixSeriesPoint A β v u)) := by
  obtain ⟨d, hdu⟩ := hu
  rw [LambertDigits.Pisot.Transfer.matrixSeriesPoint_congr_positive A β v hdu]
  apply LambertDigits.Entropy.haarGeneric_of_cubeFrameOnNat hA
  exact Pisot.coefficient_hasCubeFrame d hq hA v hv

/-- The companion-matrix
orbit of the actual coefficient series is naturally Haar generic.
-/
theorem pisotMultiValue_torus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {rank : ℕ} (a : Fin rank → ℕ) (u : ℕ → ℤ) (hu : IsMultiValue a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have hH := theoremJ (LambertDigits.Pisot.Geometry.pisotDegree β) hq
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β
    (LambertDigits.Pisot.Transfer.companion_isPisotMatrix hβ)
    (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) (LambertDigits.Pisot.Geometry.pisotTraceVector_ne_zero hβ)
    a u hu
  exact (LambertDigits.Pisot.Transfer.matrixOrbit_companion_trace hβ u) ▸ hH

/-- The full greedy expansion
uses the existing radix and absolute-value convention for signed real values.
-/
theorem pisotMultiValueNormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {rank : ℕ} (a : Fin rank → ℕ) (u : ℕ → ℤ) (hu : IsMultiValue a u) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β u) :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).mpr (pisotMultiValue_torus β hβ hq a u hu)

/-- Every actual greedy prefix
word has its Parry cylinder frequency on all natural scales.
-/
theorem pisotMultiValueWordFrequency
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {rank : ℕ} (a : Fin rank → ℕ) (u : ℕ → ℤ) (hu : IsMultiValue a u)
    (r : ℕ) (w : Fin r → ℕ) :
    Tendsto (LambertDigits.Pisot.Geometry.greedyFrequency β
      (LambertDigits.Pisot.Geometry.normalizedValue β (LambertDigits.Pisot.Geometry.betaSeries β u)) r w) atTop
      (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β r w))) :=
  (pisotMultiValueNormal β hβ hq a u hu).2 r w

#print axioms theoremJ
#print axioms pisotMultiValue_torus
#print axioms pisotMultiValueNormal
#print axioms pisotMultiValueWordFrequency
end LambertDigits.MultiValue.Model

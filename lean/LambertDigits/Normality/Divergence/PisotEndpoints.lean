import LambertDigits.Normality.Divergence.Pisot.CubeFrame
import LambertDigits.Normality.Divergence.PisotFiniteType
import LambertDigits.Entropy.DirectSequences
import LambertDigits.Pisot.Transfer.TracePoint
import LambertDigits.Pisot.Transfer.SeriesIdentification
import LambertDigits.Pisot.Parry.Endpoints
import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # Pisot matrices and full greedy expansions for the divergence class -/

noncomputable section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: thm:J (Theorem 7.1). Every irreducible integral Pisot matrix
of degree at least two, with arbitrary nonzero integral seed vector. -/
theorem theoremJ
    (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    (a : ℕ) (u : ℕ → ℤ) (hu : IsMStarDiv a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Transfer.matrixOrbit A (LambertDigits.Pisot.Transfer.matrixSeriesPoint A β v u)) := by
  obtain ⟨d, hdu⟩ := hu
  rw [LambertDigits.Pisot.Transfer.matrixSeriesPoint_congr_positive A β v hdu]
  apply LambertDigits.Entropy.haarGeneric_of_cubeFrameOnNat hA
  exact Pisot.coefficient_hasCubeFrame d hA v hv (pisotMatrixFiniteType hq hA d.two_le_a)

/-- Paper: cor:pisot-lambert (Corollary 7.2). The companion-matrix
orbit of the actual coefficient series is naturally Haar generic. -/
theorem pisotMStar_torus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (a : ℕ) (u : ℕ → ℤ) (hu : IsMStarDiv a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have hH := theoremJ (LambertDigits.Pisot.Geometry.pisotDegree β) hq
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β
    (LambertDigits.Pisot.Transfer.companion_isPisotMatrix hβ)
    (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) (LambertDigits.Pisot.Geometry.pisotTraceVector_ne_zero hβ)
    a u hu
  exact (LambertDigits.Pisot.Transfer.matrixOrbit_companion_trace hβ u) ▸ hH

/-- Paper: cor:pisot-lambert (Corollary 7.2). The full greedy expansion
uses the existing radix and absolute-value convention for signed real values. -/
theorem pisotMStarNormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (a : ℕ) (u : ℕ → ℤ) (hu : IsMStarDiv a u) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β u) :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).mpr (pisotMStar_torus β hβ hq a u hu)

/-- Paper: cor:pisot-lambert (Corollary 7.2). Every actual greedy prefix
word has its Parry cylinder frequency on all natural scales. -/
theorem pisotMStarWordFrequency
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (a : ℕ) (u : ℕ → ℤ) (hu : IsMStarDiv a u)
    (r : ℕ) (w : Fin r → ℕ) :
    Tendsto (LambertDigits.Pisot.Geometry.greedyFrequency β
      (LambertDigits.Pisot.Geometry.normalizedValue β (LambertDigits.Pisot.Geometry.betaSeries β u)) r w) atTop
      (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β r w))) :=
  (pisotMStarNormal β hβ hq a u hu).2 r w

/-- Paper: cor:pisot-lambert (Corollary 7.2). The genuine Lambert series
has a naturally Haar-generic companion orbit. -/
theorem pisotLambertTorus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  rw [← LambertDigits.Pisot.Transfer.betaSeries_tau_eq_erdosBorweinBeta hβ.1]
  exact pisotMStar_torus β hβ hq 2 _
    (isMStarDiv_of_isMStar LambertDigits.Resonance.ZeroBlocks.tauCoefficients_isMStar)

/-- Paper: cor:pisot-lambert (Corollary 7.2). The genuine Lambert series
has the full greedy Parry-normal expansion. -/
theorem pisotLambertNormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).mpr (pisotLambertTorus β hβ hq)

#check @theoremJ
#check @pisotMStar_torus
#check @pisotMStarNormal
#check @pisotMStarWordFrequency
#check @pisotLambertTorus
#check @pisotLambertNormal
#print axioms theoremJ
#print axioms pisotMStar_torus
#print axioms pisotMStarNormal
#print axioms pisotMStarWordFrequency
#print axioms pisotLambertTorus
#print axioms pisotLambertNormal

end LambertDigits.Normality.Divergence

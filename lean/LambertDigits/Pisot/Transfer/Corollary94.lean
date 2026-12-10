import LambertDigits.Pisot.Transfer.Endpoints
import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # Corollary, including its literal Lambert series

The scalar result covers the full class M*_a.  The torus statement precedes
and is independent of the Bertrand--Mathis translation to greedy normality.
-/

namespace LambertDigits.Pisot.Transfer

/-- Corollary for the full coefficient class, in the torus formulation.
-/
theorem corollary_9_4_torus
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have hH := theorem_9_3_torus hStandard hBaker (LambertDigits.Pisot.Geometry.pisotDegree β)
    (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β (companion_isPisotMatrix hβ)
    (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) (LambertDigits.Pisot.Geometry.pisotTraceVector_ne_zero hβ)
    a u hu
  exact (matrixOrbit_companion_trace hβ u) ▸ hH

/-- Full greedy beta-normality, with Bertrand--Mathis explicitly supplied. -/
theorem corollary_9_4
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β u) :=
  (hBM β hβ hβint _).mpr (corollary_9_4_torus hStandard hBaker β hβ hβint a u hu)

/-- The paper's equivalent algebraic-degree hypothesis. -/
theorem corollary_9_4_of_degree
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  apply corollary_9_4 hBM hStandard hBaker β hβ _ a u hu
  intro hi
  have heq := (LambertDigits.Pisot.Geometry.pisotDegree_eq_one_iff_integer β).mpr hi
  omega

/-- The actual Lambert sum has a Haar-generic consecutive-power orbit. -/
theorem corollary_9_4_lambert_torus
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  rw [← betaSeries_tau_eq_erdosBorweinBeta hβ.1]
  exact corollary_9_4_torus hStandard hBaker β hβ hβint 2 _
    LambertDigits.Resonance.ZeroBlocks.tauCoefficients_isMStar

/-- The actual Lambert sum is normal for every noninteger Pisot base. -/
theorem corollary_9_4_lambert
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (erdosBorweinBeta β) :=
  (hBM β hβ hβint _).mpr (corollary_9_4_lambert_torus hStandard hBaker β hβ hβint)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.corollary_9_4_torus
#print axioms LambertDigits.Pisot.Transfer.corollary_9_4
#print axioms LambertDigits.Pisot.Transfer.corollary_9_4_of_degree
#print axioms LambertDigits.Pisot.Transfer.corollary_9_4_lambert_torus
#print axioms LambertDigits.Pisot.Transfer.corollary_9_4_lambert

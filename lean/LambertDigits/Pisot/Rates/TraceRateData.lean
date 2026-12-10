import LambertDigits.Pisot.Rates.EffectiveIntegrated
import LambertDigits.Pisot.Rates.ExplicitCubeGeometry
import LambertDigits.Rates.Pisot.MatrixEntropyRate
import LambertDigits.Pisot.Transfer.TracePoint

/-! # Explicit finite data for the trace-series Pisot rate

`thm:rate-pisot`: the grid, target constants, padding and bottom
band are literal expressions. Spectral certificates and the printed
finite-type constants are supplied separately from the active primes.
-/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Averages.MatrixCore
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {β : ℝ}

/-- Finite algebraic and Diophantine data for the effective rate.
No scale, convergence modulus or entropy assertion is a field. -/
structure PisotRateData (a : ℕ) {β : ℝ} (hβ : IsPisot β) where
  spectral : PisotSpectralData (companionMatrix (minpoly ℤ β)) β
  kappa : ℝ
  c0 : ℝ
  kappa_ge_two : 2 ≤ kappa
  c0_pos : 0 < c0
  finite_type : ∀ p : ℤ, ∀ r : ℕ, 1 ≤ r →
    c0 * (r : ℝ)^(-kappa) ≤ |multiplicativeAngle a β - (p : ℝ)/r|

/-- The finite certificates exist for every nonintegral Pisot base
and every active coefficient parameter. The scale itself is never
selected by this existence statement. -/
theorem pisotRateData_nonempty (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β)
    (ha : 2 ≤ a) : Nonempty (PisotRateData a hβ) := by
  obtain ⟨D⟩ := (companion_isPisotMatrix hβ).exists_spectralData
  obtain ⟨κ,c₀,hκ,hc₀,htype⟩ := pisotMatrixFiniteType hq (companion_isPisotMatrix hβ) ha
  exact ⟨⟨D,κ,c₀,hκ,hc₀,htype⟩⟩

/-- A fixed admissible grid read directly from the companion matrix. -/
def traceRateGrid (β : ℝ) : ℕ :=
  ⌈4*(1+integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β)))⌉₊+1

theorem traceRateGrid_pos (β : ℝ) : 0 < traceRateGrid β := Nat.succ_pos _

theorem traceRateGrid_admissible (β : ℝ) :
    admissibleGrid (companionMatrix (minpoly ℤ β)) (traceRateGrid β) := by
  have hJ : (0 : ℝ) < traceRateGrid β := Nat.cast_pos.mpr (traceRateGrid_pos β)
  have hh := Nat.le_ceil (4*(1+integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))))
  have hlt : 4*(1+integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) <
      (traceRateGrid β : ℝ) := by
    unfold traceRateGrid
    push_cast
    linarith
  unfold admissibleGrid
  exact (div_lt_iff₀ hJ).mpr (by linarith)

/-- The power vector is the actual expanding component of the
integer trace seed, so no sign or infinite-series comparison enters. -/
def traceRateGeometry (hβ : IsPisot β) :
    CubeExchangeGeometry (companionMatrix (minpoly ℤ β)) β
      (powerVector (pisotDegree β) β) (traceRateGrid β) (traceRateGrid_pos β) :=
  explicitCubeGeometry (companionMatrix (minpoly ℤ β)) β hβ.1
    (powerVector (pisotDegree β) β)
    (by
      simpa only [expandingPart_companion_trace hβ] using
        (expandingPart_ne_zero (companion_isPisotMatrix hβ) (pisotTraceVector hβ)
          (pisotTraceVector_ne_zero hβ)))
    (by
      simpa only [expandingPart_companion_trace hβ] using
        (expandingPart_eigen (companion_isPisotMatrix hβ) (pisotTraceVector hβ)))
    (traceRateGrid β) (traceRateGrid_pos β) (traceRateGrid_admissible β)

/-- The exact two-sided logarithmic padding. -/
def traceRatePadding (d : MStarDataDiv a) (hβ : IsPisot β) (t : PisotRateData a hβ) : ℝ :=
  4/(d.tailExponent*commonCutRate t.spectral)

theorem traceRatePadding_pos (d : MStarDataDiv a) (hβ : IsPisot β)
    (t : PisotRateData a hβ) : 0 < traceRatePadding d hβ t :=
  div_pos (by norm_num) (mul_pos d.tailExponent_pos
    (commonCutRate_pos (companion_isPisotMatrix hβ) t.spectral))

/-- The explicit integrated entropy coefficient for the trace seed. -/
def traceEntropyCoefficient (hβ : IsPisot β) (t : PisotRateData a hβ) : ℝ :=
  frameErrorCoefficient t.spectral.toStableEigenlinesDecomposition (traceRateGrid β)
    (signedGainConstant a (matrixRateBottomConstant a β) β t.kappa)

/-- The explicit active mass for the complete original trace orbit. -/
def traceEntropyMass (d : MStarDataDiv a) (hβ : IsPisot β) (t : PisotRateData a hβ) : ℝ :=
  pisotFrameMassThreshold d (traceRatePadding d hβ t) (matrixRateBottomConstant a β)
    t.spectral.toStableEigenlinesDecomposition (powerVector (pisotDegree β) β)
    (stableNormBound t.spectral (pisotTraceVector hβ)) (stableRate t.spectral)
    (traceRateGrid β) (traceRateGrid_pos β) (traceRateGeometry hβ) t.kappa t.c0

theorem traceEntropyCoefficient_pos (d : MStarDataDiv a) (hβ : IsPisot β)
    (t : PisotRateData a hβ) : 0 < traceEntropyCoefficient hβ t := by
  apply frameErrorCoefficient_pos hβ.1
  exact signedGainConstant_pos d (matrixRateBottomConstant_pos a β) hβ.1
    (by linarith [t.kappa_ge_two])

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.pisotRateData_nonempty
#print axioms LambertDigits.Pisot.Rates.traceRateGrid_pos
#print axioms LambertDigits.Pisot.Rates.traceRateGrid_admissible
#print axioms LambertDigits.Pisot.Rates.traceRateGeometry
#print axioms LambertDigits.Pisot.Rates.traceRatePadding_pos
#print axioms LambertDigits.Pisot.Rates.traceEntropyCoefficient_pos

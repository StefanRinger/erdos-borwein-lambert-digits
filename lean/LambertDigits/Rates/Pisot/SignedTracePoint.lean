import LambertDigits.Rates.Pisot.RadixEntropy

/-! The integer trace seed with the actual sign of the coefficient series. -/
noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The canonical expanding projection is odd on integer seeds. -/
theorem expandingPart_neg_seed (hA : IsPisotMatrix A β) (v : Fin q→ℤ) :
    expandingPart A β (-v) = -expandingPart A β v := by
  obtain ⟨D⟩:=hA.exists_spectralData
  rw [D.expandingPart_eq hA.1,D.expandingPart_eq hA.1]
  have he : intVectorCast (-v) = -intVectorCast v := by funext i; simp [intVectorCast]
  rw [he,map_neg]

/-- Negative trace is an actual nonzero integral seed for the negative series. -/
theorem matrixSeriesPoint_negative_trace (hβ : IsPisot β) (u : ℕ→ℤ) :
    matrixSeriesPoint (companionMatrix (minpoly ℤ β)) β (-pisotTraceVector hβ) u =
      powerPoint β (-betaSeries β u) := by
  unfold LambertDigits.Pisot.Transfer.matrixSeriesPoint
  rw [expandingPart_neg_seed (companion_isPisotMatrix hβ),
    expandingPart_companion_trace hβ]
  funext i
  change (((betaSeries β u)*(-(β^i.val)):ℝ):UnitAddCircle)=
    (((β^i.val)*(-betaSeries β u):ℝ):UnitAddCircle)
  congr 1
  ring

/-- The seed is chosen from the two fixed integral trace vectors. -/
def signedTraceVector (hβ : IsPisot β) (u : ℕ→ℤ) : Fin (pisotDegree β)→ℤ :=
  if 0≤betaSeries β u then pisotTraceVector hβ else -pisotTraceVector hβ

theorem signedTraceVector_ne_zero (hβ : IsPisot β) (u : ℕ→ℤ) :
    signedTraceVector hβ u≠0 := by
  unfold signedTraceVector
  split
  · exact pisotTraceVector_ne_zero hβ
  · exact neg_ne_zero.mpr (pisotTraceVector_ne_zero hβ)

/-- Exact absolute-value series identification, including signed input coefficients. -/
theorem matrixSeriesPoint_signed_trace (hβ : IsPisot β) (u : ℕ→ℤ) :
    matrixSeriesPoint (companionMatrix (minpoly ℤ β)) β (signedTraceVector hβ u) u =
      powerPoint β |betaSeries β u| := by
  unfold signedTraceVector
  split_ifs with h
  · rw [matrixSeriesPoint_companion_trace hβ,abs_of_nonneg h]
  · rw [matrixSeriesPoint_negative_trace hβ,abs_of_neg (lt_of_not_ge h)]

/-- The normalized companion orbit differs from the absolute original series
by exactly the fixed normalization exponent. -/
theorem normalized_series_orbit_shift (hβ : IsPisot β) (u : ℕ→ℤ) (n : ℕ) :
    (integerTorusEndomorphism (companionMatrix (minpoly ℤ β)))^[n]
      (matrixSeriesPoint (companionMatrix (minpoly ℤ β)) β (signedTraceVector hβ u) u) =
    (integerTorusEndomorphism (companionMatrix (minpoly ℤ β)))^[n+normalizationExponent β (betaSeries β u)]
      (powerPoint β (normalizedValue β (betaSeries β u))) := by
  rw [matrixSeriesPoint_signed_trace]
  change matrixOrbit _ (powerPoint β |betaSeries β u|) n =
    matrixOrbit _ (powerPoint β (normalizedValue β (betaSeries β u))) _
  rw [matrixOrbit_powerPoint hβ.2.1,matrixOrbit_powerPoint hβ.2.1]
  exact (congrFun (LambertDigits.Pisot.Parry.torusPowerOrbit_div_pow_shift
    (ne_of_gt (zero_lt_one.trans hβ.1)) |betaSeries β u| (pisotDegree β)
    (normalizationExponent β (betaSeries β u))) n).symm

end LambertDigits.Rates.Pisot

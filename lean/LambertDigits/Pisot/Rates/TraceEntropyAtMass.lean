import LambertDigits.Pisot.Rates.TraceRateData
import LambertDigits.Pisot.Rates.EffectiveSelection

/-! # The finite entropy budget for the original coefficient series

`thm:rate-pisot`: the integer trace seed identifies the original
signed power orbit. The finite source, remainder, recovery, atom and
gain inequalities are all discharged before the word-rate transfer.
-/

noncomputable section
open Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Averages.MatrixCore
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {a : ℕ} {β : ℝ}

/-- The actual raw power orbit has the finite near-scale entropy
bound at every mass beyond the displayed trace threshold. -/
theorem trace_series_near_entropy_of_mass (d : MStarDataDiv a) (hβ : IsPisot β)
    (t : PisotRateData a hβ) (Y : ℕ)
    (hmass : traceEntropyMass d hβ t ≤ lambda d Y)
    (theta : ℝ) (ht : 0 < theta) (htm : theta ≤ 1/6) (hY : 2/theta ≤ (Y : ℝ)) :
    ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
      (ell d Y : ℝ)*logb 2 β -
        3*(ell d Y : ℝ)*(traceEntropyCoefficient hβ t*budgetWeight (nu d Y))/theta ≤
          averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β))
            (traceRateGrid β) (traceRateGrid_pos β)
            (dyadicOrbitLaw (torusPowerOrbit β (betaSeries β d.coeff) (pisotDegree β)) V)
            (ell d Y) := by
  let A := companionMatrix (minpoly ℤ β)
  have hA : IsPisotMatrix A β := companion_isPisotMatrix hβ
  let D := t.spectral
  let c := commonCutRate D
  have hc : 0 < c := commonCutRate_pos hA D
  let padding := traceRatePadding d hβ t
  have hp : 0 < padding := traceRatePadding_pos d hβ t
  have hforward : 4 ≤ padding*(d.tailExponent*log β) := by
    have hh := mul_le_mul_of_nonneg_left (commonCutRate_le_expanding D) d.tailExponent_pos.le
    have hm := mul_le_mul_of_nonneg_left hh hp.le
    have he : padding*(d.tailExponent*c) = 4 := by
      change (4/(d.tailExponent*c))*(d.tailExponent*c) = 4
      field_simp [hc.ne', d.tailExponent_pos.ne']
    rw [he] at hm
    exact hm
  have hbackward : 4 ≤ padding*(d.tailExponent*(-log (stableRate D))) := by
    have hh := mul_le_mul_of_nonneg_left (commonCutRate_le_contracting D) d.tailExponent_pos.le
    have hm := mul_le_mul_of_nonneg_left hh hp.le
    have he : padding*(d.tailExponent*c) = 4 := by
      change (4/(d.tailExponent*c))*(d.tailExponent*c) = 4
      field_simp [hc.ne', d.tailExponent_pos.ne']
    rw [he] at hm
    exact hm
  let v := powerVector (pisotDegree β) β
  let w := D.stableProjection (intVectorCast (pisotTraceVector hβ))
  let kernel := fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w
  have hv : integerMatrixEquiv A hA.det_ne_zero v = β • v := by
    simpa only [A, v, expandingPart_companion_trace hβ] using
      expandingPart_integerEquiv_eigen hA (pisotTraceVector hβ)
  have hfull : ∀ m, torusQuotient (bilateralFullPoint β d.coeff v kernel m) =
      (integerTorusEndomorphism A)^[m] (powerPoint β (betaSeries β d.coeff)) := by
    intro m
    have hh := (matrix_bilateralIdentity hA D (pisotTraceVector hβ)
      (show IsMStarDiv a d.coeff from ⟨d,fun _ _ => rfl⟩) m).symm
    simpa only [A, v, w, kernel, expandingPart_companion_trace hβ,
      matrixSeriesPoint_companion_trace hβ, matrixOrbit, pisotDegree] using hh
  have hmean := integrated_pisot_entropy_of_mass d padding (matrixRateBottomConstant a β)
    hp.le (matrixRateBottomConstant_pos a β) hA D.toStableEigenlinesDecomposition
    (stableNormBound_nonneg D (pisotTraceVector hβ)) (stableRate_pos D) (stableRate_lt_one D)
    hforward hbackward v w hv (stableNormBound_decay hA D (pisotTraceVector hβ))
    (powerPoint β (betaSeries β d.coeff)) hfull (traceRateGrid β) (traceRateGrid_pos β)
    (traceRateGeometry hβ) t.kappa_ge_two t.c0_pos t.finite_type
    (matrixRateBottomConstant_large d hβ.1) Y hmass
  exact near_raw_cube_entropy_of_frame_mean d padding (matrixRateBottomConstant a β)
    hβ D.toStableEigenlinesDecomposition v kernel (betaSeries β d.coeff) t.kappa
    (traceRateGrid β) (traceRateGrid_pos β) Y ht htm hY hmean

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.trace_series_near_entropy_of_mass

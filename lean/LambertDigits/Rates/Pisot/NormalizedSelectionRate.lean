import LambertDigits.Rates.Pisot.RadixScales
import LambertDigits.Rates.Pisot.SignedTracePoint
import LambertDigits.Pisot.Transfer.CubeLimitingEntropy

/-! The normalized full coefficient series. -/
noncomputable section
open Filter Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}
set_option backward.isDefEq.respectTransparency false

/-- The actual absolute-value and radix-normalized coefficient series satisfies F1.
No bound or sign condition on the original series is assumed. -/
theorem normalized_near_scale_entropy_rate (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) (J : ℕ) (hJ : 0<J)
    (hgrid : admissibleGrid (companionMatrix (minpoly ℤ β)) J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ theta : ℝ,0<theta→theta≤1/6→2/theta≤(Y:ℝ)→
      ∃ V : ℝ,(Y:ℝ)≤V ∧ V≤(1+theta)*(Y:ℝ) ∧
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
          3*LambertDigits.Rates.Arithmetic.ell d Y*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta≤
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure (pisotDegree β) J)
          (cubeFrameSymbols (companionMatrix (minpoly ℤ β)) J hJ
            (powerPoint β (normalizedValue β (betaSeries β d.coeff))))
          (LambertDigits.Rates.Arithmetic.ell d Y) V := by
  obtain ⟨C,hC,hmean⟩:=matrix_near_scale_entropy_rate d hq (companion_isPisotMatrix hβ)
    (signedTraceVector hβ d.coeff) (signedTraceVector_ne_zero hβ d.coeff) J hJ hgrid
  obtain ⟨Cs,hCs,hshift⟩:=matrix_fixed_shift_cost_rate d (companion_isPisotMatrix hβ)
    J (normalizationExponent β (betaSeries β d.coeff))
  refine ⟨C+Cs,by positivity,?_⟩
  filter_upwards [hmean,hshift,(LambertDigits.Rates.Arithmetic.nu_tendsto d).eventually_ge_atTop 1]
    with Y hm hs hnu
  intro theta ht htm hY
  obtain ⟨V,hV0,hV1,hH⟩:=hm theta ht htm hY
  refine ⟨V,hV0,hV1,?_⟩
  have he : 0<(LambertDigits.Rates.Arithmetic.ell d Y:ℝ):=
    (d.activeScale_pos (Y:ℝ)).trans_le (LambertDigits.Rates.Arithmetic.lambda_le_ell d Y)
  have hy2 : 2≤(Y:ℝ):=LambertDigits.Rates.rate_scale_two_le ht (by linarith) hY
  have hfinite:=integrated_cube_entropy_shift (companion_isPisotMatrix hβ)
    (matrixSeriesPoint (companionMatrix (minpoly ℤ β)) β (signedTraceVector hβ d.coeff) d.coeff)
    (powerPoint β (normalizedValue β (betaSeries β d.coeff)))
    (normalizationExponent β (betaSeries β d.coeff)) (LambertDigits.Rates.Arithmetic.ell d Y) J hJ
    (normalized_series_orbit_shift hβ d.coeff) (hy2.trans hV0)
  have hc := (div_le_iff₀ he).mp (hs V hV0)
  have hw : 0≤budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y):=budgetWeight_nonneg hnu
  have hextra : (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*(Cs*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))≤
      3*LambertDigits.Rates.Arithmetic.ell d Y*(Cs*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta := by
    apply (le_div_iff₀ ht).mpr
    have hz : 0≤(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*(Cs*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)):=by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show theta≤3 by linarith) hz]
  have hsplit : 3*LambertDigits.Rates.Arithmetic.ell d Y*((C+Cs)*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta=
      3*LambertDigits.Rates.Arithmetic.ell d Y*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta+
      3*LambertDigits.Rates.Arithmetic.ell d Y*(Cs*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta:=by ring
  rw [hsplit]
  dsimp only [pisotDegree] at hH hfinite ⊢
  nlinarith [hfinite]

/-- The same closed rate in the literal averaged-cube entropy notation. -/
theorem normalized_near_scale_cube_entropy_rate (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) (J : ℕ) (hJ : 0<J)
    (hgrid : admissibleGrid (companionMatrix (minpoly ℤ β)) J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ theta : ℝ,0<theta→theta≤1/6→2/theta≤(Y:ℝ)→
      ∃ V : ℝ,(Y:ℝ)≤V ∧ V≤(1+theta)*(Y:ℝ) ∧
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
          3*LambertDigits.Rates.Arithmetic.ell d Y*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta≤
        averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
          (dyadicOrbitLaw (torusPowerOrbit β (normalizedValue β (betaSeries β d.coeff))
            (pisotDegree β)) V) (LambertDigits.Rates.Arithmetic.ell d Y) := by
  obtain ⟨C,hC,hmain⟩:=normalized_near_scale_entropy_rate d hβ hq J hJ hgrid
  refine ⟨C,hC,?_⟩
  filter_upwards [hmain] with Y hY
  intro theta ht htm hbound
  obtain ⟨V,hV,hV',hH⟩:=hY theta ht htm hbound
  refine ⟨V,hV,hV',?_⟩
  have hv : 1≤V:=(by have :=LambertDigits.Rates.rate_scale_two_le ht (by linarith) hbound; linarith : 1≤(Y:ℝ)).trans hV
  have he:=averagedCubeBlockEntropy_dyadicOrbitLaw (companionMatrix (minpoly ℤ β)) J hJ
    (powerPoint β (normalizedValue β (betaSeries β d.coeff))) (LambertDigits.Rates.Arithmetic.ell d Y) hv
  change averagedCubeBlockEntropy _ _ _
    (dyadicOrbitLaw (matrixOrbit _ (powerPoint β (normalizedValue β (betaSeries β d.coeff)))) V) _=_ at he
  rw [matrixOrbit_powerPoint hβ.2.1] at he
  rw [he]
  exact hH

end LambertDigits.Rates.Pisot

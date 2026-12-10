import LambertDigits.Profiles.Adaptive.ShiftedScales

/-! # The small exponents and centering rates at the actual shifted scales -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem rootReciprocalTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun i => (sqrt (v i : ℝ))⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hv)).inv_tendsto_atTop

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem shiftedSmallExponentTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (A : ℝ) :
    Tendsto (fun i => A / sqrt (v i : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using (rootReciprocalTendsto hv).const_mul A

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem shiftedNuSmallExponentTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (A t : ℝ) :
    Tendsto (fun i => nu (shiftedScale (v i) t) * (A / sqrt (v i : ℝ))) atTop (𝓝 0) := by
  have h := (shiftedNuDivRootTendsto hv t).const_mul A
  simp only [mul_zero] at h
  convert! h using 1
  funext i
  ring

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem shiftedPoissonExponentTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (A t : ℝ) :
    Tendsto (fun i => Window.mu (shiftedScale (v i) t) * (A / sqrt (v i : ℝ)) ^ 2)
      atTop (𝓝 (A ^ 2)) := by
  have h := (shiftedMuDivCenterTendsto hv t).const_mul (A ^ 2)
  simp only [mul_one] at h
  convert! h using 1
  funext i
  rw [div_pow, sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem shiftedRootRatioTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ) :
    Tendsto (fun i => sqrt (shiftedLambda (v i) t) / sqrt (v i : ℝ)) atTop (𝓝 1) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (shiftedLambdaDivCenterTendsto hv t)
  simp only [sqrt_one] at h
  apply h.congr'
  filter_upwards [(shiftedLambdaTendsto hv t).eventually_ge_atTop 0] with i hi
  exact sqrt_div hi _

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The true centered Poisson mean has the same limiting shift t.
-/
theorem shiftedPoissonCenterTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ) :
    Tendsto (fun i => (Window.mu (shiftedScale (v i) t) - (v i : ℝ)) / sqrt (v i : ℝ))
      atTop (𝓝 t) := by
  have h := (shiftedMuCenterErrorTendsto hv t).add_const t
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hv.eventually_ge_atTop 1] with i hi
  have hpos : (0 : ℝ) < v i := by exact_mod_cast (show 0 < v i by omega)
  unfold shiftedLambda
  field_simp [(sqrt_pos.2 hpos).ne']
  ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.rootReciprocalTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedSmallExponentTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedNuSmallExponentTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedPoissonExponentTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedRootRatioTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedPoissonCenterTendsto

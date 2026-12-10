import LambertDigits.Additive.ActiveWindowLimits
import LambertDigits.Normality.Divergence.ActiveScaleComparison

/-! # Active mass on the actual dilated source interval

Only the existing full-prime window estimate is used. The output scale,
true sample N=Dξ Y and active set are unchanged.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every fixed positive multiple of the actual sample eventually lies between Y and Y squared. -/
theorem sourceScaleBounds {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop,
      Y ≤ c * sampleScale w Y ∧ c * sampleScale w Y ≤ Y ^ 2 := by
  have hD := ((tendsto_natCast_atTop_atTop.comp (dilationTendsto hdiv)).const_mul_atTop hc)
  filter_upwards [hD.eventually_ge_atTop 1,
    scaledDilationLeOutput hdiv (max 1 c) (le_max_left _ _),
    eventually_ge_atTop (0 : ℝ)] with Y hDlo hDup hY
  have hDhi : c * (dilation w Y : ℝ) ≤ Y :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Nat.cast_nonneg _)).trans hDup
  constructor
  · calc
      Y = 1 * Y := by ring
      _ ≤ (c * (dilation w Y : ℝ)) * Y := mul_le_mul_of_nonneg_right hDlo hY
      _ = c * sampleScale w Y := by simp only [sampleScale]; ring
  · calc
      c * sampleScale w Y = (c * (dilation w Y : ℝ)) * Y := by
        simp only [sampleScale]; ring
      _ ≤ Y * Y := mul_le_mul_of_nonneg_right hDhi hY
      _ = Y^2 := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active source mass differs from ξ(Y) by an absolute bounded amount. -/
theorem sourceActiveMassBounds {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ activeScale w (c * sampleScale w Y) - activeScale w Y ∧
      activeScale w (c * sampleScale w Y) - activeScale w Y ≤ Real.log 2 + 1 := by
  obtain ⟨X₀,_hX₀,hM⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  filter_upwards [sourceScaleBounds hdiv c hc,eventually_ge_atTop X₀,
    eventually_gt_atTop (1 : ℝ)] with Y hBounds hYX hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hZ1 : 1 < c * sampleScale w Y := hY.trans_le hBounds.1
  have hZ0 : 0 < c * sampleScale w Y := lt_trans zero_lt_one hZ1
  have hLogUpper : Real.log (c * sampleScale w Y) ≤ 2 * Real.log Y := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hZ0 hBounds.2
  have hLogLog : Real.log (Real.log (c * sampleScale w Y)) -
      Real.log (Real.log Y) ≤ Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos hZ1) hLogUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY).ne'] at h
    linarith
  have hWindow : LambertDigits.Arithmetic.Model.primeWindow Y (c * sampleScale w Y) ≤ Real.log 2 + 1 := by
    have h := (abs_le.mp (hM Y (c * sampleScale w Y) hYX hBounds.1)).2
    linarith
  have hActive := LambertDigits.Normality.Divergence.activeMass_sub_bounds (primeSet w) hY0.le hBounds.1
  change 0 ≤ (2 + activeScale w (c * sampleScale w Y)) - (2 + activeScale w Y) ∧
    (2 + activeScale w (c * sampleScale w Y)) - (2 + activeScale w Y) ≤
      LambertDigits.Arithmetic.Model.primeWindow Y (c * sampleScale w Y) at hActive
  constructor <;> linarith [hActive.1,hActive.2]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active exponential moment has precisely the required exp(ξ/2) scale. -/
theorem sourceExponentialMassBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (activeScale w (c * sampleScale w Y) / 2) ≤
        Real.exp ((Real.log 2 + 1) / 2) * Real.exp (activeScale w Y / 2) := by
  filter_upwards [sourceActiveMassBounds hdiv c hc] with Y hY
  calc
    _ ≤ Real.exp ((Real.log 2 + 1) / 2 + activeScale w Y / 2) :=
      Real.exp_le_exp.mpr (by linarith [hY.2])
    _ = _ := Real.exp_add _ _

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.sourceScaleBounds
#print axioms LambertDigits.Additive.Active.sourceActiveMassBounds
#print axioms LambertDigits.Additive.Active.sourceExponentialMassBound

import LambertDigits.Additive.ActivePrimeWindow
import LambertDigits.Pisot.Transfer.ActiveScaleBounds

/-! # Existing active-window analysis at the literal additive scale

The geometric adapters specialize the existing LambertDigits.Pisot.Transfer active-scale
inequalities to the exact sum ξ, using activeIndicatorMass to remove the
original initial two. No quantitative divergence rate is assumed.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing universal active-mass upper bound at ξ. -/
theorem activeScaleUpper (w : ℕ → ℕ) :
    ∀ᶠ Y : ℝ in atTop, activeScale w Y ≤ 2 * Real.log (Real.log Y) := by
  filter_upwards [LambertDigits.Pisot.Transfer.eventually_active_mass_le_two_log_log (fun p => (w p : ℤ))]
    with Y hY
  rw [activeIndicatorMass] at hY
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every fixed multiple of the dilation is smaller than the output scale. -/
theorem scaledDilationLeOutput {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (c : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop, c * (dilation w Y : ℝ) ≤ Y := by
  have hRatio : Tendsto (fun Y : ℝ => (2*c)*Real.log Y/Y) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc,id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2*c)
  filter_upwards [dilationLeActiveScale hdiv,activeScaleUpper w,
    eventually_gt_atTop (1 : ℝ),
    hRatio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with Y hD hξ hY hratio
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hlog : Real.log (Real.log Y) ≤ Real.log Y := Real.log_le_self (Real.log_pos hY).le
  have hDlog : (dilation w Y : ℝ) ≤ 2 * Real.log Y := by linarith
  calc
    c * (dilation w Y : ℝ) ≤ c * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left hDlog (by linarith)
    _ = (2*c) * Real.log Y := by ring
    _ ≤ Y := (div_le_one hY0).mp hratio.le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true upper prime boundary lies below Y. -/
theorem windowUpperLeOutput {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, windowUpper w Y ≤ Y := by
  filter_upwards [scaledDilationLeOutput hdiv 1 (by norm_num),
    (activeScaleTendsto hdiv).eventually_ge_atTop 2,eventually_gt_atTop (1 : ℝ)]
    with Y hD hξ hY
  simp only [one_mul] at hD
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := sampleScalePos (w := w) hY0
  have hξ0 : 0 < activeScale w Y := by linarith
  have hNup : sampleScale w Y ≤ Y^2 := by
    simpa only [sampleScale,pow_two] using mul_le_mul_of_nonneg_right hD hY0.le
  have hlogN : Real.log (sampleScale w Y) ≤ 2 * Real.log Y := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hN0 hNup
  have hpow : (16 : ℝ) ≤ activeScale w Y ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 4
    norm_num at h
    exact h
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hN0 _) hY0).mp
  rw [Real.log_rpow hN0]
  calc
    (activeScale w Y ^ 4)⁻¹ * Real.log (sampleScale w Y) ≤
        (activeScale w Y ^ 4)⁻¹ * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ ≤ Real.log Y := by
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (pow_pos hξ0 4)).mpr
      nlinarith [Real.log_pos hY]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual unrounded lower boundary lies below the actual upper boundary. -/
theorem windowOrderedEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, activeScale w Y ^ 12 ≤ windowUpper w Y := by
  filter_upwards [activeScaleUpper w,
    (LambertDigits.Pisot.Transfer.exp_half_div_pow_tendsto (activeScaleTendsto hdiv) 16).eventually_ge_atTop 1,
    (activeScaleTendsto hdiv).eventually_gt_atTop 0,eventually_gt_atTop (1 : ℝ)]
    with Y hupper hexp hξ0 hY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := sampleScalePos (w := w) hY0
  have hpoly : activeScale w Y ^ 16 ≤ Real.exp (activeScale w Y / 2) := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hξ0 16)).mp hexp
  have hexpY : Real.exp (activeScale w Y / 2) ≤ Real.log Y := by
    calc
      _ ≤ Real.exp (Real.log (Real.log Y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.log Y := Real.exp_log (Real.log_pos hY)
  have hlogNY : Real.log Y ≤ Real.log (sampleScale w Y) :=
    Real.log_le_log hY0 (outputScaleLeSample hY0.le)
  have hdivbound : activeScale w Y ^ 12 ≤
      Real.log (sampleScale w Y) / activeScale w Y ^ 4 := by
    apply (le_div_iff₀ (pow_pos hξ0 4)).mpr
    calc
      activeScale w Y ^ 12 * activeScale w Y ^ 4 = activeScale w Y ^ 16 := by ring
      _ ≤ Real.log (sampleScale w Y) := hpoly.trans (hexpY.trans hlogNY)
  have hlast : Real.log (sampleScale w Y) / activeScale w Y ^ 4 ≤ windowUpper w Y := by
    rw [windowUpper,Real.rpow_def_of_pos hN0]
    have h := Real.add_one_le_exp (Real.log (sampleScale w Y) * (activeScale w Y ^ 4)⁻¹)
    simpa only [div_eq_mul_inv] using (by linarith :
      Real.log (sampleScale w Y) * (activeScale w Y ^ 4)⁻¹ ≤
        Real.exp (Real.log (sampleScale w Y) * (activeScale w Y ^ 4)⁻¹))
  exact hdivbound.trans hlast

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true upper window endpoint diverges. -/
theorem windowUpperTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (windowUpper w) atTop atTop :=
  tendsto_atTop_mono' atTop (windowOrderedEventually hdiv)
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp (activeScaleTendsto hdiv))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine rounded active window has the already established logarithmic loss. -/
theorem activeWindowLoss {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      0 ≤ activeScale w Y - windowMass w Y ∧
      activeScale w Y - windowMass w Y ≤ 16 * Real.log (activeScale w Y) + K := by
  obtain ⟨K,X₀,hK,_hX₀,hbound⟩ := activeWindowLossOfGeometry
  refine ⟨K,hK,?_⟩
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
      (activeScaleTendsto hdiv)).eventually_ge_atTop X₀,
    (windowUpperTendsto hdiv).eventually_ge_atTop X₀,
    windowOrderedEventually hdiv,windowUpperLeOutput hdiv]
    with Y hξ hY hXL hXU hLU hUY
  exact hbound w Y hξ hY hXL hXU hLU hUY

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true active intensity divided by ξ tends to one through all real scales. -/
theorem activeWindowRatio {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (fun Y : ℝ => windowMass w Y / activeScale w Y) atTop (𝓝 1) := by
  obtain ⟨K,_hK,herror⟩ := activeWindowLoss hdiv
  have hlog : Tendsto (fun Y : ℝ => Real.log (activeScale w Y) / activeScale w Y)
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (activeScaleTendsto hdiv)
  have hsum := (hlog.const_mul 16).add ((activeScaleTendsto hdiv).const_div_atTop K)
  simp only [mul_zero,add_zero] at hsum
  have hquot : Tendsto (fun Y : ℝ =>
      (16 * Real.log (activeScale w Y) + K) / activeScale w Y) atTop (𝓝 0) :=
    hsum.congr (fun Y => by ring)
  have hlower : Tendsto (fun Y : ℝ =>
      1 - (16 * Real.log (activeScale w Y) + K) / activeScale w Y) atTop (𝓝 1) := by
    simpa only [sub_zero] using hquot.const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [herror,(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y he hξ
    have hbound : activeScale w Y - (16 * Real.log (activeScale w Y) + K) ≤ windowMass w Y := by
      linarith [he.2]
    have h := div_le_div_of_nonneg_right hbound hξ.le
    rwa [sub_div,div_self hξ.ne'] at h
  · filter_upwards [herror,(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y he hξ
    exact (div_le_one hξ).mpr (by linarith [he.1])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), quantitative two-sided active-window bounds without a density constant. -/
theorem activeWindowBounds {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop,
      activeScale w Y / 2 ≤ windowMass w Y ∧ windowMass w Y ≤ activeScale w Y := by
  obtain ⟨K,_hK,herror⟩ := activeWindowLoss hdiv
  filter_upwards [herror,(activeScaleTendsto hdiv).eventually_gt_atTop 0,
    (activeWindowRatio hdiv).eventually
      (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with Y he hξ hratio
  constructor
  · have h := (le_div_iff₀ hξ).mp hratio.le
    linarith
  · linarith [he.1]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual Poisson mean diverges. -/
theorem activeWindowTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (windowMass w) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_
    ((activeScaleTendsto hdiv).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [activeWindowBounds hdiv] with Y hY
  exact hY.1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the saturated modulus is below every fixed positive power of the actual sample N=DY. -/
theorem modulusPowerBound {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ Y : ℝ in atTop, (modulus w Y : ℝ) ≤ sampleScale w Y ^ a := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,activeScaleUpper w,
    eventually_gt_atTop (1 : ℝ),
    (LambertDigits.Pisot.Transfer.exp_half_div_pow_tendsto (activeScaleTendsto hdiv) 13).eventually_ge_atTop
      (86/a)] with Y hξ hν hupper hY hexp
  have hξ0 : 0 < activeScale w Y := by linarith
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := sampleScalePos (w := w) hY0
  have hpoly : (86/a) * activeScale w Y ^ 13 ≤ Real.exp (activeScale w Y/2) :=
    (le_div_iff₀ (pow_pos hξ0 13)).mp hexp
  have hexpY : Real.exp (activeScale w Y / 2) ≤ Real.log Y := by
    calc
      _ ≤ Real.exp (Real.log (Real.log Y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.log Y := Real.exp_log (Real.log_pos hY)
  have hbound : 86 * activeScale w Y ^ 13 ≤ a * Real.log Y := by
    have h := mul_le_mul_of_nonneg_left (hpoly.trans hexpY) ha.le
    field_simp [ha.ne'] at h
    linarith
  have hlogN : Real.log Y ≤ Real.log (sampleScale w Y) :=
    Real.log_le_log hY0 (outputScaleLeSample hY0.le)
  have hlogQ : Real.log (modulus w Y : ℝ) ≤ Real.log (sampleScale w Y) * a := by
    calc
      _ ≤ 86 * activeScale w Y ^ 13 := modulusLogBound hξ hν
      _ ≤ a * Real.log Y := hbound
      _ ≤ a * Real.log (sampleScale w Y) := mul_le_mul_of_nonneg_left hlogN ha.le
      _ = Real.log (sampleScale w Y) * a := mul_comm _ _
  rw [Real.rpow_def_of_pos hN0]
  simpa only [Real.exp_log (show (0 : ℝ) < modulus w Y by exact_mod_cast modulusPos w Y)] using
    Real.exp_le_exp.mpr hlogQ

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.activeWindowLoss
#print axioms LambertDigits.Additive.Active.activeWindowRatio
#print axioms LambertDigits.Additive.Active.activeWindowTendsto
#print axioms LambertDigits.Additive.Active.modulusPowerBound

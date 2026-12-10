import LambertDigits.Additive.NonlinearExteriorSources

/-! # Vanishing true nonlinear exterior-source means -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original Mertens estimate at the fixed exterior height 6Y. -/
theorem exteriorPrimeReciprocalBound :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop, primeReciprocal (6*Y) ≤ scale Y+C := by
  obtain ⟨B,hB⟩ := mertens_threshold
  obtain ⟨X₀,_hX₀,hX⟩ := hB 1 (by norm_num)
  refine ⟨B+Real.log 2+1,?_⟩
  filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop (6 : ℝ)] with Y hYX hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hM := (abs_le.mp (hX (6*Y) (by linarith))).2
  have hlog6 : Real.log 6 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogup : Real.log (6*Y) ≤ 2*Real.log Y := by
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hll : Real.log (Real.log (6*Y)) ≤ scale Y+Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < 6*Y)) hlogup
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY1).ne'] at h
    simpa only [scale,PaperParameter.lambda,add_comm] using h
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
literal nonlinear exterior envelope vanishes on all real scales. -/
theorem exteriorErrorTendsto : Tendsto exteriorError atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := exteriorPrimeReciprocalBound
  let A : ℝ := C/2+momentError (3/2)
  have h3 : Tendsto (fun Y => 3*scale Y) atTop atTop :=
    scaleTendsto.const_mul_atTop (by norm_num : (0 : ℝ)<3)
  have hzero : Tendsto (fun Y => (12*Real.exp A)*Real.exp (-(3*scale Y))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul (12*Real.exp A)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by unfold exteriorError; positivity)) ?_ hzero
  filter_upwards [hC,scaleTendsto.eventually_ge_atTop 0] with Y hCY hlam
  have hlog : (1/3 : ℝ) ≤ Real.log (3/2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<3/2)
    norm_num at h
    exact h
  have hmul := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 12*scale Y by positivity)
  have hexp : Real.log (3/2)*(-(12*scale Y)) +
      (1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2) ≤ A-3*scale Y := by
    dsimp [A]
    nlinarith
  calc
    exteriorError Y = 12*Real.exp (Real.log (3/2)*(-(12*scale Y))+
        (1/2 : ℝ)*primeReciprocal (6*Y)+momentError (3/2)) := by
      unfold exteriorError
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<3/2),mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ ≤ 12*Real.exp (A-3*scale Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
true nonlinear exterior mean has its finite tail at every sufficiently large scale. -/
theorem exteriorCellMeanEventuallyBound {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop, ∀η : ℝ, 0 < η → η ≤ 1/2 →
      exteriorCellMean alpha η Y ≤ exteriorError Y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),scaleTendsto.eventually_ge_atTop 0,
    PaperParameter.eventually_four_Q_le_N,marginLtWordLengthEventually ha ha3]
    with Y hY hl hN hx η hη hhalf
  exact exteriorCellMeanLe ha hl hY hη hhalf hN hx

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
unchanged original AP mean of exterior cells tends to zero, without an AS input. -/
theorem exteriorCellMeanTendsto {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hhalf : η ≤ 1/2) :
    Tendsto (exteriorCellMean alpha η) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (exteriorCellMeanNonneg alpha η)) ?_ exteriorErrorTendsto
  filter_upwards [exteriorCellMeanEventuallyBound ha ha3] with Y hY
  exact hY η hη hhalf

end LambertDigits.Additive.Nonlinear

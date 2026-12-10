import LambertDigits.Additive.NonlinearParameters
import LambertDigits.Arithmetic.Model.ParameterRatios

/-! # Exact nonlinear margin and word normalization at every real scale -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
log-log scale diverges through all real output cutoffs. -/
theorem scaleTendsto : Tendsto scale atTop atTop := PaperParameter.lambda_tendsto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every fixed
positive power of the original scale diverges without selecting scales. -/
theorem scalePowerTendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y : ℝ => (scale Y)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp scaleTendsto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
floor in the nonlinear word length has vanishing relative error. -/
theorem wordLengthRatio {alpha : ℝ} (ha : 0 < alpha) :
    Tendsto (fun Y : ℝ => (wordLength alpha Y : ℝ)/(scale Y)^((3+alpha)/2))
      atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (scalePowerTendsto (by linarith))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
nonlinear word length tends to infinity on all real scales. -/
theorem wordLengthTendsto {alpha : ℝ} (ha : 0 < alpha) :
    Tendsto (wordLength alpha) atTop atTop :=
  tendsto_nat_floor_atTop.comp (scalePowerTendsto (by linarith))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
rounded margin divided by lambda^alpha tends to 12^alpha. -/
theorem marginRatio {alpha : ℝ} (ha : 0 < alpha) :
    Tendsto (fun Y : ℝ => (margin alpha Y : ℝ)/(scale Y)^alpha)
      atTop (𝓝 ((12 : ℝ)^alpha)) := by
  have hgrowth : Tendsto (fun Y : ℝ => (12*scale Y)^alpha) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (scaleTendsto.const_mul_atTop (by norm_num))
  have h := (tendsto_nat_ceil_div_atTop.comp hgrowth).mul_const ((12 : ℝ)^alpha)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [scaleTendsto.eventually_gt_atTop 0] with Y hY
  change ((margin alpha Y : ℝ)/(12*scale Y)^alpha)*(12 : ℝ)^alpha=
    (margin alpha Y : ℝ)/(scale Y)^alpha
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) hY.le]
  have h12 : (12 : ℝ)^alpha ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the stated
range alpha<3 is exactly what makes the nonlinear margin negligible. -/
theorem marginOverWordLength {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (fun Y : ℝ => (margin alpha Y : ℝ)/wordLength alpha Y) atTop (𝓝 0) := by
  have hdecay : Tendsto (fun Y : ℝ => (scale Y)^(alpha-(3+alpha)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < (3+alpha)/2-alpha)).comp scaleTendsto
  have h := ((marginRatio ha).mul hdecay).div (wordLengthRatio ha) (by norm_num)
  simp only [mul_zero,zero_div] at h
  apply h.congr'
  filter_upwards [scaleTendsto.eventually_gt_atTop 0,
    (wordLengthTendsto ha).eventually_ge_atTop 1] with Y hY hL
  have hL0 : (wordLength alpha Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have hp0 : (scale Y)^alpha ≠ 0 := (Real.rpow_pos_of_pos hY _).ne'
  have hq0 : (scale Y)^((3+alpha)/2) ≠ 0 := (Real.rpow_pos_of_pos hY _).ne'
  change (((margin alpha Y : ℝ)/(scale Y)^alpha)*
    (scale Y)^(alpha-(3+alpha)/2))/
    ((wordLength alpha Y : ℝ)/(scale Y)^((3+alpha)/2))=
      (margin alpha Y : ℝ)/wordLength alpha Y
  rw [Real.rpow_sub hY]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
sufficiently large literal nonlinear window has a nonempty interior. -/
theorem marginLtWordLengthEventually {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop, margin alpha Y < wordLength alpha Y := by
  filter_upwards [(marginOverWordLength ha ha3).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    (wordLengthTendsto ha).eventually_ge_atTop 1] with Y h hL
  have hLpos : (0 : ℝ) < wordLength alpha Y := by exact_mod_cast hL
  have hh : (margin alpha Y : ℝ) < wordLength alpha Y := by
    simpa only [one_mul] using (div_lt_iff₀ hLpos).mp h
  exact_mod_cast hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
read-to-interior normalization tends to one, including both roundings. -/
theorem readLengthRatio {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (fun Y : ℝ =>
      (readLength alpha Y : ℝ)/(wordLength alpha Y-margin alpha Y : ℕ)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (marginOverWordLength ha ha3)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (marginOverWordLength ha ha3)) (by norm_num)
  simp only [add_zero,sub_zero,div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [marginLtWordLengthEventually ha ha3] with Y hM
  have hL0 : (wordLength alpha Y : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hM))
  have hdiff : (wordLength alpha Y : ℝ)-(margin alpha Y : ℝ) ≠ 0 := by
    have h : (margin alpha Y : ℝ) < wordLength alpha Y := by exact_mod_cast hM
    linarith
  change (1+(margin alpha Y : ℝ)/wordLength alpha Y)/
      (1-(margin alpha Y : ℝ)/wordLength alpha Y)=
    (readLength alpha Y : ℝ)/(wordLength alpha Y-margin alpha Y : ℕ)
  rw [readLength,Nat.cast_add,Nat.cast_sub hM.le]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
finite source-to-cell ratio is eventually at most two. -/
theorem readLengthLeTwiceInteriorEventually {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    ∀ᶠ Y : ℝ in atTop,
      readLength alpha Y ≤ 2*(wordLength alpha Y-margin alpha Y) := by
  filter_upwards [marginLtWordLengthEventually ha ha3,
    (readLengthRatio ha ha3).eventually (gt_mem_nhds (by norm_num : (1 : ℝ)<2))]
      with Y hM hR
  have hpos : (0 : ℝ) < (wordLength alpha Y-margin alpha Y : ℕ) :=
    by exact_mod_cast Nat.sub_pos_of_lt hM
  have h := (div_lt_iff₀ hpos).mp hR
  exact_mod_cast h.le

end LambertDigits.Additive.Nonlinear

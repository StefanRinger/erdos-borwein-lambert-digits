import LambertDigits.Additive.NonlinearComplexPositions

/-! # The exact nonlinear consecutive-window position comparison -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
absolute complex endpoint error uses the actual nonlinear word length. -/
def complexPositionError (alpha Y : ℝ) : ℝ :=
  3/Y+8*((Q Y : ℝ)+D Y)/N Y+2*(wordLength alpha Y : ℝ)/Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
absolute complex source-position error vanishes at every real scale. -/
theorem complexPositionErrorTendsto {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3) :
    Tendsto (complexPositionError alpha) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y : ℝ => 3/Y) atTop (𝓝 0) := tendsto_id.const_div_atTop 3
  have h := (hi.add (position_error_tendsto.const_mul 2)).add
    ((wordLengthOverOutputTendsto ha ha3).const_mul 2)
  simp only [zero_add,mul_zero] at h
  apply h.congr
  intro Y
  unfold complexPositionError
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
actual source start is compared directly with the unchanged dyadic output
scale before any class, window or dilation averaging. -/
theorem classShiftOutputBound (alpha : ℝ) {η Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2*(Q Y : ℝ) ≤ N Y) (hη : 0 < η) (hhalf : η ≤ 1/2)
    {d x : ℕ} (hd : d∈words η Y) (hx : x ≤ wordLength alpha Y)
    (f : ℕ → ℂ) (hf : ∀n,‖f n‖ ≤ 1) :
    ‖classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x))-
      LambertDigits.Digits.Laws.scaleMean f Y‖ ≤ 5*η+complexPositionError alpha Y := by
  have hp := classShiftPositionBound hY hN (dilations_pos hd) (dilations_le hd) x f hf
  have hn := LambertDigits.Digits.Laws.norm_scaleMean_dilated_sub_le f hf hη (by linarith : η < 1)
    (by linarith : 0 < Y) (D_pos Y) ((LambertDigits.Digits.Laws.mem_nearDilations (by linarith : η ≤ 1)).mpr
      ⟨dilations_restricted hd,dilations_le hd⟩)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x)))
    (LambertDigits.Digits.Laws.scaleMean f (N Y/d)) (LambertDigits.Digits.Laws.scaleMean f Y)
  have hxR : (x : ℝ) ≤ wordLength alpha Y := by exact_mod_cast hx
  have he : (1+2*(x : ℝ))/Y ≤ (1+2*(wordLength alpha Y : ℝ))/Y :=
    div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ Y)
  change ‖LambertDigits.Digits.Laws.scaleMean f (N Y/d)-LambertDigits.Digits.Laws.scaleMean f Y‖ ≤ _ at hn
  exact ht.trans ((add_le_add (hp.trans (add_le_add le_rfl he)) hn).trans_eq (by
    unfold complexPositionError
    ring))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
full consecutive-window source test, with each original start retained. -/
def wordMeanC (alpha η Y : ℝ) (R : ℕ) (f : ℕ → ℂ) : ℂ :=
  meanFinC (words η Y) (fun d =>
    meanFinC (Ioc (margin alpha Y) (wordLength alpha Y-R))
      (fun x => classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x))))

end LambertDigits.Additive.Nonlinear

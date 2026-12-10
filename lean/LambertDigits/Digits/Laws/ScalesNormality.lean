import LambertDigits.Digits.Laws.ScalesCircle
import LambertDigits.Digits.Laws.ScalesSelection
import LambertDigits.Digits.Laws.MeanComparison

/-!
# Nonvacuous good scales and the direct scale contradiction

A logarithmically full scale set is unbounded, proved directly from its
logarithmic measure. Ordinary normality forces dyadic Fourier means to zero
at every real scale. Thus the scale hitting laws give a second nonnormality
proof without transferring their test limits to logarithmic means.
-/

open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- A logarithmically full scale set cannot be bounded above. -/
theorem LogFullScaleSet.not_bddAbove {𝒴 : Set ℝ} (h𝒴 : LogFullScaleSet 𝒴) :
    ¬ BddAbove 𝒴 := by
  intro hbounded
  obtain ⟨b, hb⟩ := hbounded
  let T : ℝ := max 2 (b + 1)
  have hT2 : 2 ≤ T := le_max_left _ _
  have hbT : b < T := by
    have := le_max_right (2 : ℝ) (b + 1)
    dsimp [T]
    linarith
  have hT0 : 0 < T := by linarith
  have hbad : Tendsto (fun X : ℝ =>
      (logScaleMeasure (Set.Icc 2 X \ 𝒴)).toReal / Real.log X) atTop (𝓝 0) := by
    apply h𝒴.2.2.congr
    intro X
    rw [logScaleMeasure_real_eq_integral (measurableSet_Icc.diff h𝒴.1)
      (by intro y hy; have := hy.1.1; change 0 < y; linarith)]
  have hconstant : Tendsto (fun X : ℝ => Real.log T / Real.log X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (Real.log T)
  have hlower : Tendsto (fun X : ℝ => (Real.log X - Real.log T) / Real.log X)
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hconstant
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hlog : Real.log X ≠ 0 := (Real.log_pos (by linarith : 1 < X)).ne'
    field_simp
  have hcompare : ∀ᶠ X : ℝ in atTop,
      (Real.log X - Real.log T) / Real.log X ≤
        (logScaleMeasure (Set.Icc 2 X \ 𝒴)).toReal / Real.log X := by
    filter_upwards [eventually_ge_atTop T] with X hX
    have hsub : Set.Icc T X ⊆ Set.Icc 2 X \ 𝒴 := by
      intro y hy
      refine ⟨⟨hT2.trans hy.1, hy.2⟩, ?_⟩
      intro hyY
      have hyb := hb hyY
      linarith [hy.1]
    have hfinite : logScaleMeasure (Set.Icc 2 X \ 𝒴) ≠ ∞ :=
      measure_ne_top_of_subset Set.sdiff_subset (logScaleMeasure_Icc_ne_top X)
    have hm := ENNReal.toReal_mono hfinite (measure_mono hsub)
    rw [logScaleMeasure_Icc hT0 hX,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log hT0 hX))] at hm
    exact div_le_div_of_nonneg_right hm (Real.log_nonneg (by linarith))
  have hfalse : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlower hbad hcompare
  norm_num at hfalse

theorem LogFullScaleSet.exists_gt {𝒴 : Set ℝ} (h𝒴 : LogFullScaleSet 𝒴) (A : ℝ) :
    ∃ Y ∈ 𝒴, A < Y :=
  not_bddAbove_iff.mp h𝒴.not_bddAbove A

/-- Consequently, convergence along the good scales is not vacuous. -/
theorem LogFullScaleSet.neBot {𝒴 : Set ℝ} (h𝒴 : LogFullScaleSet 𝒴) :
    NeBot (atTop ⊓ 𝓟 𝒴) := by
  apply frequently_mem_iff_neBot.mp
  rw [frequently_atTop']
  intro A
  obtain ⟨Y, hY, hAY⟩ := h𝒴.exists_gt A
  exact ⟨Y, hAY, hY⟩

/-- Ordinary prefix average with a genuinely real endpoint and denominator. -/
def cesaroMeanReal (a : ℕ → ℂ) (Y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊Y⌋₊, a n) / (Y : ℂ)

theorem cesaroMeanReal_tendsto_of_fromOne {a : ℕ → ℂ} {c : ℂ}
    (h : Tendsto (cesaroMeanFromOne a) atTop (𝓝 c)) :
    Tendsto (cesaroMeanReal a) atTop (𝓝 c) := by
  have hN := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hr := Complex.continuous_ofReal.tendsto 1 |>.comp
    (tendsto_nat_floor_div_atTop (R := ℝ))
  have hprod := hN.mul hr
  simp only [Complex.ofReal_one, mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hfloor : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hn : (⌊Y⌋₊ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ⌊Y⌋₊ ≠ 0)
  simp only [Function.comp_def, cesaroMeanFromOne, cesaroMeanReal,
    Complex.ofReal_div, Complex.ofReal_natCast]
  exact div_mul_div_cancel₀ hn

/-- Exact real-endpoint identity, before taking any limit. -/
theorem scaleMean_eq_cesaroMeanReal (a : ℕ → ℂ) {Y : ℝ} (hY : 0 < Y) :
    scaleMean a Y = 2 * cesaroMeanReal a (2 * Y) - cesaroMeanReal a Y := by
  have hf : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hsum := Finset.sum_Ioc_consecutive a (Nat.zero_le ⌊Y⌋₊) hf
  have hIoc (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hIoc, hIoc] at hsum
  have hwindow : (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, a n) =
      (∑ n ∈ Icc 1 ⌊2 * Y⌋₊, a n) - ∑ n ∈ Icc 1 ⌊Y⌋₊, a n := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hsum
  unfold scaleMean cesaroMeanReal
  rw [hwindow]
  have hyc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  push_cast
  field_simp

/-- Ordinary Cesàro convergence yields the same dyadic mean at every real scale. -/
theorem scaleMean_tendsto_of_cesaro {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {c : ℂ}
    (h : Tendsto (cesaroMean a) atTop (𝓝 c)) :
    Tendsto (scaleMean a) atTop (𝓝 c) := by
  have hreal := cesaroMeanReal_tendsto_of_fromOne
    ((cesaroMeanFromOne_tendsto_iff a ha).2 h)
  have htwice := hreal.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim := (htwice.const_mul (2 : ℂ)).sub hreal
  have heq : (2 : ℂ) * c - c = c := by ring
  rw [heq] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (scaleMean_eq_cesaroMeanReal a hY).symm

/-- A normal number has zero dyadic Fourier mean on all sufficiently large real scales. -/
theorem normal_fourier_scale {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (scaleMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))))
      atTop (𝓝 0) :=
  scaleMean_tendsto_of_cesaro (fun _ => (norm_phaseChar _).le)
    (normal_fourier_cesaro hB hx hk)

/-- Direct scale proof of Q₂ nonnormality; no transfer to logarithmic test means. -/
theorem qTwo_not_normal_direct_scale (hT : hitLawMinusScales) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  letI : NeBot (atTop ⊓ 𝓟 𝒴) := h𝒴.neBot
  intro hn
  have hz := (normal_fourier_scale (by decide : 2 ≤ 2) hn (by decide : (1 : ℤ) ≠ 0))
    |>.mono_left (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)
  have hp := qTwo_fourier_scale_limit_on 𝒴 htests 1
  exact fourierLimitMinus_ne_zero 1 (tendsto_nhds_unique hp hz)

/-- Direct scale proof of E(2) nonnormality on the original nonempty scale filter. -/
theorem erdosBorwein_two_not_normal_direct_scale {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  letI : NeBot (atTop ⊓ 𝓟 𝒴) := h𝒴.neBot
  intro hn
  have hz := (normal_fourier_scale (by decide : 2 ≤ 2) hn (by decide : (1 : ℤ) ≠ 0))
    |>.mono_left (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)
  have hp := erdosBorwein_two_fourier_scale_limit_on hπ 𝒴 htests 1
  exact fourierLimitTau_ne_zero π 1 (tendsto_nhds_unique hp hz)

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.LogFullScaleSet.not_bddAbove
#print axioms LambertDigits.Digits.Laws.LogFullScaleSet.neBot
#print axioms LambertDigits.Digits.Laws.normal_fourier_scale
#print axioms LambertDigits.Digits.Laws.qTwo_not_normal_direct_scale
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_not_normal_direct_scale

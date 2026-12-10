import LambertDigits.Digits.Laws.FourierConnection
import LambertDigits.Digits.Laws.TailEndpoints

/-! # Direct Fourier limits on the original good scale set

The cutoff is removed before passing to logarithmic means. The scale set
is an input and is not changed. This is the binary part of Theorem.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

theorem scale_binary_fourier_error (c : ℕ → ℕ)
    (hs : Summable (fun n : ℕ => (c n : ℝ) / (2 : ℝ) ^ n))
    {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ N : ℕ, (∑ a ∈ Icc 1 N, (c a : ℝ)) ≤ D * N)
    {R : ℕ} (hR : 1 ≤ R) {Y : ℝ} (hY : 0 < Y) (k : ℤ) :
    ‖scaleMean (fun m => phaseChar
        ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c))) Y -
      scaleMean (fun m => phaseChar
        ((k : ℝ) * finiteColumnSum c R m)) Y‖ ≤
      (6 * Real.pi * |(k : ℝ)| * D / (2 : ℝ) ^ R) *
        (1 + (R : ℝ) / Y) := by
  unfold scaleMean
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hY]
  have ht := scale_columnTail_le_uniform (fun n => Nat.cast_nonneg (c n)) hD hp hR hY
  have hsum : (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ‖phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c)) -
        phaseChar ((k : ℝ) * finiteColumnSum c R m)‖) ≤
      (2 * Real.pi * |(k : ℝ)|) *
        ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail (fun a => (c a : ℝ)) R m := by
    rw [mul_sum]
    exact sum_le_sum (fun m _ => binary_fourier_error c hs R m k)
  have hmul := mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 2 * Real.pi * |(k : ℝ)|)
  calc
    _ ≤ (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        ‖phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * binarySeries c)) -
          phaseChar ((k : ℝ) * finiteColumnSum c R m)‖) / Y :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hY.le
    _ ≤ ((2 * Real.pi * |(k : ℝ)|) *
        ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail (fun a => (c a : ℝ)) R m) / Y :=
      div_le_div_of_nonneg_right hsum hY.le
    _ = (2 * Real.pi * |(k : ℝ)|) *
        ((∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, columnTail (fun a => (c a : ℝ)) R m) / Y) := by ring
    _ ≤ (2 * Real.pi * |(k : ℝ)|) *
        ((3 * D) / (2 : ℝ) ^ R * (1 + (R : ℝ) / Y)) := hmul
    _ = _ := by ring

/-- Fixed cutoff first, scale limit second, removal of the cutoff last. -/
theorem scaleMean_tendsto_of_finite_tests
    (𝒴 : Set ℝ) (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) (P : ℕ → ℂ)
    {C : ℝ} {L : ℂ} (hC : 0 ≤ C)
    (hP : Tendsto P atTop (𝓝 L))
    (hf : ∀ R : ℕ, 1 ≤ R →
      Tendsto (scaleMean (f R)) (atTop ⊓ 𝓟 𝒴) (𝓝 (P R)))
    (herr : ∀ R : ℕ, 1 ≤ R → ∀ Y : ℝ, 0 < Y →
      ‖scaleMean a Y - scaleMean (f R) Y‖ ≤
        (C / (2 : ℝ) ^ R) * (1 + (R : ℝ) / Y)) :
    Tendsto (scaleMean a) (atTop ⊓ 𝓟 𝒴) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hε6 : 0 < ε / 6 := by positivity
  have hpclose : ∀ᶠ R in atTop, ‖P R - L‖ < ε / 3 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hP) (ε / 3) hε3
  have hdecay : ∀ᶠ R in atTop, C / (2 : ℝ) ^ R < ε / 6 :=
    (tendsto_binary_decay C).eventually_lt_const hε6
  obtain ⟨R, hR, hsmall, hclose⟩ :=
    ((eventually_ge_atTop 1).and (hdecay.and hpclose)).exists
  have hfactorlim : Tendsto (fun Y : ℝ => 1 + (R : ℝ) / Y) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_inv_atTop_zero.const_mul (R : ℝ)).const_add 1
  have hfactor : ∀ᶠ Y : ℝ in atTop ⊓ 𝓟 𝒴, 1 + (R : ℝ) / Y < 2 :=
    (hfactorlim.eventually_lt_const (by norm_num)).filter_mono inf_le_left
  have hpositive : ∀ᶠ Y : ℝ in atTop ⊓ 𝓟 𝒴, 0 < Y :=
    (eventually_gt_atTop (0 : ℝ)).filter_mono inf_le_left
  have htest : ∀ᶠ Y : ℝ in atTop ⊓ 𝓟 𝒴,
      ‖scaleMean (f R) Y - P R‖ < ε / 3 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hf R hR)) (ε / 3) hε3
  filter_upwards [hpositive, hfactor, htest] with Y hY hfac htestY
  have hc : 0 ≤ C / (2 : ℝ) ^ R := by positivity
  have herror : ‖scaleMean a Y - scaleMean (f R) Y‖ < ε / 3 := by
    have hbound := herr R hR Y hY
    have hm := mul_le_mul_of_nonneg_left hfac.le hc
    have hstrict : C / (2 : ℝ) ^ R * 2 < ε / 3 := by linarith
    exact hbound.trans_lt (hm.trans_lt hstrict)
  rw [dist_eq_norm]
  have htri := norm_add_le (scaleMean a Y - scaleMean (f R) Y)
    (scaleMean (f R) Y - L)
  have htri2 := norm_add_le (scaleMean (f R) Y - P R) (P R - L)
  simp only [sub_add_sub_cancel] at htri htri2
  linarith

/-- The original witness set is preserved, with no logarithmic averaging. -/
theorem qTwo_fourier_scale_limit_on (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonMinus R θ))) (k : ℤ) :
    Tendsto (scaleMean (fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo))))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (fourierLimitMinus k)) := by
  apply scaleMean_tendsto_of_finite_tests 𝒴
    (a := fun m => phaseChar ((k : ℝ) * ((2 : ℝ) ^ m * qTwo)))
    (f := fun R => testMinus R (thetaMinus R k))
    (P := fun R => poissonMinus R (thetaMinus R k))
    (C := 12 * Real.pi * |(k : ℝ)|)
  · positivity
  · exact tendsto_poissonMinus k
  · intro R hR
    exact hT R hR (thetaMinus R k)
  · intro R hR Y hY
    have h := scale_binary_fourier_error columnsMinus summable_columnsMinus
      (by norm_num : (0 : ℝ) ≤ 2) columnsMinus_prefix hR hY k
    simp only [binarySeries_columnsMinus, phase_finite_columnsMinus] at h
    convert h using 1 <;> ring

/-- All marked frequencies on the exact given hitting-law scale set. -/
theorem erdosBorwein_two_fourier_scale_limit_on {π : MarkDensity}
    (hπ : marksDensities π) (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonTau π R θ))) (k : ℤ) :
    Tendsto (scaleMean (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (fourierLimitTau π k)) := by
  apply scaleMean_tendsto_of_finite_tests 𝒴
    (a := fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))
    (f := fun R => testTau R (thetaTau R k))
    (P := fun R => poissonTau π R (thetaTau R k))
    (C := 48 * Real.pi * |(k : ℝ)|)
  · positivity
  · exact hπ.tendsto_poissonTau k
  · intro R hR
    exact hT R hR (thetaTau R k)
  · intro R hR Y hY
    have h := scale_binary_fourier_error columnsTau summable_columnsTau
      (by norm_num : (0 : ℝ) ≤ 8) columnsTau_prefix hR hY k
    simp only [binarySeries_columnsTau, phase_finite_columnsTau R hR] at h
    convert h using 1 <;> ring

end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.scale_binary_fourier_error
#print axioms LambertDigits.Digits.Laws.qTwo_fourier_scale_limit_on
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_fourier_scale_limit_on

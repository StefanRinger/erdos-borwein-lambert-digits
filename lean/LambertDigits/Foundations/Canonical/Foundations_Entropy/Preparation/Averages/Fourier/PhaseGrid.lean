import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.VectorBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Rounding

/-! # Comparing the rounded grid phase with the real arithmetic phase

The real phase is rounded only after adding its deterministic offset. Product-grid
characters then agree exactly with the real exponential of the rounded phase, and
the `2πTF/M` pointwise error also bounds the finite expectation.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M T : ℕ} [NeZero M]

/-- The character of a finite sum is the product of its characters.
-/
theorem phaseChar_sum {κ : Type*} (s : Finset κ) (x : κ → ℝ) :
    phaseChar (∑ j ∈ s, x j) = ∏ j ∈ s, phaseChar (x j) := by
  simp only [phaseChar, ofReal_mul, ofReal_sum, mul_sum]
  exact Complex.exp_sum s _

/-- Integer product frequencies on the grid agree with real phase characters.
-/
theorem gridChar_int_mul (a k : ℤ) :
    ZMod.stdAddChar ((a : ZMod M) * (k : ZMod M)) =
      phaseChar ((a : ℝ) * ((k : ℝ) / M)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, phaseChar]
  congr 1
  push_cast
  ring

/-- Round the entire real phase to the finite dither grid.
-/
noncomputable def roundedGrid (A : Fin T → ℝ) : Fin T → ZMod M :=
  fun j => (⌊(M : ℝ) * A j⌋ : ZMod M)

/-- The finite grid character of the rounded phase is exactly the corresponding
real character, without any error term.
-/
theorem gridVectorChar_roundedGrid (a : Fin T → ZMod M) (A : Fin T → ℝ) :
    gridVectorChar a (roundedGrid A) =
      phaseChar (∑ j, (a j).valMinAbs * ((⌊(M : ℝ) * A j⌋ : ℝ) / M)) := by
  rw [gridVectorChar, phaseChar_sum]
  refine prod_congr rfl fun j _ => ?_
  change ZMod.stdAddChar (a j * (⌊(M : ℝ) * A j⌋ : ZMod M)) = _
  simpa only [ZMod.coe_valMinAbs] using
    gridChar_int_mul (M := M) (a j).valMinAbs ⌊(M : ℝ) * A j⌋

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- An expected difference is bounded by a uniform pointwise bound.
-/
theorem norm_complexMean_sub_le (f g : ι → ℂ) {C : ℝ}
    (h : ∀ i ∈ S.s, ‖f i - g i‖ ≤ C) :
    ‖S.complexMean f - S.complexMean g‖ ≤ C := by
  rw [← S.complexMean_sub]
  calc ‖S.complexMean (fun i => f i - g i)‖
      ≤ ∑ i ∈ S.s, S.w i * ‖f i - g i‖ := S.norm_complexMean_le _
    _ ≤ ∑ i ∈ S.s, S.w i * C :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (S.w_nonneg i hi)
    _ = C := by rw [← sum_mul, S.sum_w, one_mul]

/-- The real arithmetic characteristic function in an integer frequency vector.
-/
noncomputable def phaseVectorMean (A : ι → Fin T → ℝ) (a : Fin T → ℤ) : ℂ :=
  S.complexMean (fun i => phaseChar (∑ j, (a j : ℝ) * A i j))

/-- Rounding changes the finite characteristic function by at most `2πTF/M`. The phase may be arbitrary and real-valued.
-/
theorem norm_gridVectorCharMean_sub_phaseVectorMean_le (A : ι → Fin T → ℝ)
    (a : Fin T → ZMod M) {F : ℝ} (hF : 0 ≤ F)
    (ha : ∀ j, |((a j).valMinAbs : ℝ)| ≤ F) :
    ‖S.gridVectorCharMean (fun i => roundedGrid (A i)) a -
      S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤ 2 * Real.pi * T * F / M := by
  unfold gridVectorCharMean phaseVectorMean
  apply S.norm_complexMean_sub_le
  intro i _
  rw [gridVectorChar_roundedGrid]
  exact norm_phaseChar_rounding_sub_le (NeZero.pos M) hF
    (fun j => ((a j).valMinAbs : ℝ)) (A i) ha

/-- The compact Fejér frequency box satisfies the real rounding bound.
-/
theorem norm_gridVectorCharMean_sub_phaseVectorMean_le_of_mem
    (A : ι → Fin T → ℝ) {F : ℕ} (a : Fin T → ZMod M)
    (ha : a ∈ gridFrequencyBox F T) :
    ‖S.gridVectorCharMean (fun i => roundedGrid (A i)) a -
      S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        2 * Real.pi * T * F / M := by
  apply S.norm_gridVectorCharMean_sub_phaseVectorMean_le A a (Nat.cast_nonneg F)
  intro j
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast (((mem_gridFrequencyBox_iff F a).mp ha j).le)

end Sample

end LambertDigits.Averages

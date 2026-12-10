import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherNoise
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.PhaseGrid
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.GridBoxes

/-! # The finite discrete-dither probability estimate

A nonzero frequency either vanishes because of the box factor, or its real
arithmetic characteristic function is small. Rounding uses one eighth of the
Fourier budget, and the arithmetic estimate uses one quarter. The resulting
finite Fourier inversion gives the `11/8` box bound of Proposition.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M T q F : ℕ} [NeZero M]

/-- The rounded real phase plus both independent grid dithers.
-/
noncomputable def discreteDitherGrid {ι : Type*} (A : ι → Fin T → ℝ)
    (p : ι × ((Fin T → Fin q) × (Fin T → ZMod M))) : Fin T → ZMod M :=
  roundedGrid (A p.1) + boxFejerGrid q p.2

/-- The mesh condition in the repaired proof gives one eighth of the coefficient
budget to rounding.
-/
theorem rounding_budget_le (hF : 0 < F)
    (hmesh : 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T ≤ M) :
    2 * Real.pi * T * F / M ≤ 1 / (8 * ((2 * F : ℕ) : ℝ) ^ T) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hden : 0 < 8 * ((2 * F : ℕ) : ℝ) ^ T := by positivity
  apply (div_le_div_iff₀ hMr hden).mpr
  calc (2 * Real.pi * T * F) * (8 * ((2 * F : ℕ) : ℝ) ^ T)
      = 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T := by ring
    _ ≤ M := hmesh
    _ = 1 * M := (one_mul _).symm

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Enlarge a sample by independent box and Fejér noise.
-/
noncomputable def dither (T : ℕ) (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M) :
    LambertDigits.Averages.Sample (ι × ((Fin T → Fin q) × (Fin T → ZMod M))) :=
  S.prod (boxFejerSample T hq hF hFM)

/-- The dithered characteristic function factors into its arithmetic and noise
parts.
-/
theorem dither_gridVectorCharMean (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M)
    (A : ι → Fin T → ℝ) (a : Fin T → ZMod M) :
    (S.dither T hq hF hFM).gridVectorCharMean (discreteDitherGrid A) a =
      S.gridVectorCharMean (fun i => roundedGrid (A i)) a *
        (boxDitherSpectrum hq a * fejerDitherSpectrum hF hFM a) := by
  exact (S.gridVectorCharMean_prod_add (boxFejerSample T hq hF hFM)
    (fun i => roundedGrid (A i)) (boxFejerGrid q) a).trans
      (congrArg (S.gridVectorCharMean (fun i => roundedGrid (A i)) a * ·)
        (boxFejerSample_gridVectorCharMean hq hF hFM a))

/-- Dithering cannot increase the norm of a grid coefficient.
-/
theorem norm_dither_gridVectorCharMean_le (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M)
    (A : ι → Fin T → ℝ) (a : Fin T → ZMod M) :
    ‖(S.dither T hq hF hFM).gridVectorCharMean (discreteDitherGrid A) a‖ ≤
      ‖S.gridVectorCharMean (fun i => roundedGrid (A i)) a‖ := by
  rw [S.dither_gridVectorCharMean, norm_mul]
  have hnoise : ‖boxDitherSpectrum hq a * fejerDitherSpectrum hF hFM a‖ ≤ 1 := by
    rw [← boxFejerSample_gridVectorCharMean]
    exact norm_gridVectorCharMean_le_one _ _ _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnoise (norm_nonneg _)

/-- The Fejér cutoff survives addition of an arbitrary real arithmetic phase.
-/
theorem dither_gridVectorCharMean_eq_zero (hq : 0 < q) (hF : 0 < F)
    (hFM : 2 * F ≤ M) (A : ι → Fin T → ℝ) (a : Fin T → ZMod M)
    (ha : a ∉ gridFrequencyBox F T) :
    (S.dither T hq hF (by omega : F ≤ M)).gridVectorCharMean (discreteDitherGrid A) a = 0 := by
  rw [S.dither_gridVectorCharMean, fejerDitherSpectrum_eq_zero hF hFM a ha,
    mul_zero, mul_zero]

/-- The arithmetic estimate and mesh rounding together use three eighths of the
available Fourier budget. A zero box factor needs no arithmetic estimate.
-/
theorem norm_dither_gridVectorCharMean_le_three_eighths (hq : 0 < q) (hF : 0 < F)
    (hFM : 2 * F ≤ M) (A : ι → Fin T → ℝ)
    (hmesh : 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T ≤ M)
    (a : Fin T → ZMod M) (ha : a ∈ gridFrequencyBox F T)
    (hsmall : boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * F : ℕ) : ℝ) ^ T)) :
    ‖(S.dither T hq hF (by omega : F ≤ M)).gridVectorCharMean
      (discreteDitherGrid A) a‖ ≤ 3 / (8 * ((2 * F : ℕ) : ℝ) ^ T) := by
  by_cases hbox : boxDitherSpectrum hq a = 0
  · rw [S.dither_gridVectorCharMean, hbox, zero_mul, mul_zero, norm_zero]
    positivity
  · have hround := (S.norm_gridVectorCharMean_sub_phaseVectorMean_le_of_mem A a ha).trans
      (rounding_budget_le hF hmesh)
    have hphase := hsmall hbox
    calc ‖(S.dither T hq hF (by omega : F ≤ M)).gridVectorCharMean
          (discreteDitherGrid A) a‖
        ≤ ‖S.gridVectorCharMean (fun i => roundedGrid (A i)) a‖ :=
          S.norm_dither_gridVectorCharMean_le hq hF (by omega) A a
      _ ≤ ‖S.gridVectorCharMean (fun i => roundedGrid (A i)) a -
            S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ +
          ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ :=
            (norm_le_insert' _ _).trans_eq (add_comm _ _)
      _ ≤ 1 / (8 * ((2 * F : ℕ) : ℝ) ^ T) + 1 / (4 * ((2 * F : ℕ) : ℝ) ^ T) :=
          add_le_add hround hphase
      _ = 3 / (8 * ((2 * F : ℕ) : ℝ) ^ T) := by ring

/-- **Discrete-dither box estimate for Proposition.** The real arithmetic
characteristic function is the only unproved input in this implication. The box,
Fejér, finite inversion and rounding steps are all included, with constant `11/8`.
-/
theorem dither_gridBox_law_le_eleven_eighths {s₀ : ℕ} (hq : 0 < q) (hs₀ : 0 < s₀)
    (hM : q * s₀ = M) (hF : 0 < F) (hFM : 2 * F ≤ M) (A : ι → Fin T → ℝ)
    (hmesh : 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T ≤ M)
    (hsmall : ∀ (a : Fin T → ZMod M), a ∈ gridFrequencyBox F T →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * F : ℕ) : ℝ) ^ T)) (c : Fin T → ℕ) :
    (S.dither T hq hF (by omega : F ≤ M)).law
      (fun p => gridBoxCode q (discreteDitherGrid A p)) c ≤
        (11 / 8 : ℝ) / (s₀ : ℝ) ^ T := by
  apply gridBox_law_le_eleven_eighths_of_fourier _ _ hq hs₀ hM hF
  · exact S.dither_gridVectorCharMean_eq_zero hq hF hFM A
  · intro a ha ha0
    exact S.norm_dither_gridVectorCharMean_le_three_eighths hq hF hFM A hmesh a ha
      (hsmall a ha ha0)

end Sample

end LambertDigits.Averages

import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.VectorBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Box

/-! # Independent discrete box and Fejér noise

The box and Fejér noises are independent, as are all their coordinates. Their
product-grid characteristic function factors exactly. Box resonances vanish,
while the Fejér factor removes every frequency outside a finite box
(Lemma and Proposition).
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M T q F : ℕ} [NeZero M]

/-- Product of the scalar box coefficients.
-/
noncomputable def boxDitherSpectrum (hq : 0 < q) (a : Fin T → ZMod M) : ℂ :=
  ∏ j, (boxSample q hq).gridCharMean (boxGrid q) (a j)

/-- Product of the scalar Fejér coefficients.
-/
noncomputable def fejerDitherSpectrum (hF : 0 < F) (hFM : F ≤ M)
    (a : Fin T → ZMod M) : ℂ :=
  ∏ j, (fejerSample hF hFM).gridCharMean id (a j)

/-- The independent product of all box and Fejér coordinates.
-/
noncomputable def boxFejerSample (T : ℕ) (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M) :
    Sample ((Fin T → Fin q) × (Fin T → ZMod M)) :=
  ((boxSample q hq).power T).prod ((fejerSample hF hFM).power T)

/-- Add the independent box and Fejér grid coordinates.
-/
def boxFejerGrid (q : ℕ) (p : (Fin T → Fin q) × (Fin T → ZMod M)) : Fin T → ZMod M :=
  (fun j => boxGrid q (p.1 j)) + p.2

/-- The two independent dither factors multiply exactly.
-/
theorem boxFejerSample_gridVectorCharMean (hq : 0 < q) (hF : 0 < F) (hFM : F ≤ M)
    (a : Fin T → ZMod M) :
    (boxFejerSample T hq hF hFM).gridVectorCharMean (boxFejerGrid q) a =
      boxDitherSpectrum hq a * fejerDitherSpectrum hF hFM a := by
  exact (Sample.gridVectorCharMean_prod_add ((boxSample q hq).power T)
    ((fejerSample hF hFM).power T) (fun (v : Fin T → Fin q) j => boxGrid q (v j))
    (fun (u : Fin T → ZMod M) => u) a).trans
      (congrArg₂ (· * ·) ((boxSample q hq).power_gridVectorCharMean (boxGrid q) a)
        ((fejerSample hF hFM).power_gridVectorCharMean id a))

/-- The product box coefficient has norm at most one.
-/
theorem norm_boxDitherSpectrum_le_one (hq : 0 < q) (a : Fin T → ZMod M) :
    ‖boxDitherSpectrum hq a‖ ≤ 1 := by
  unfold boxDitherSpectrum
  rw [← Sample.power_gridVectorCharMean]
  exact Sample.norm_gridVectorCharMean_le_one _ _ _

/-- The product Fejér coefficient has norm at most one.
-/
theorem norm_fejerDitherSpectrum_le_one (hF : 0 < F) (hFM : F ≤ M)
    (a : Fin T → ZMod M) : ‖fejerDitherSpectrum hF hFM a‖ ≤ 1 := by
  unfold fejerDitherSpectrum
  rw [← Sample.power_gridVectorCharMean]
  exact Sample.norm_gridVectorCharMean_le_one _ _ _

/-- A product frequency outside the Fejér box has coefficient zero.
-/
theorem fejerDitherSpectrum_eq_zero (hF : 0 < F) (hFM : 2 * F ≤ M)
    (a : Fin T → ZMod M) (ha : a ∉ gridFrequencyBox F T) :
    fejerDitherSpectrum hF (by omega : F ≤ M) a = 0 := by
  have hnot : ¬∀ j, (a j).valMinAbs.natAbs < F :=
    fun h => ha ((mem_gridFrequencyBox_iff F a).mpr h)
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  unfold fejerDitherSpectrum
  apply prod_eq_zero (mem_univ j)
  rw [fejerSample_gridCharMean hF hFM, Nat.sub_eq_zero_of_le hj,
    Nat.cast_zero, zero_div]

/-- The combined dither therefore has exactly compact frequency support.
-/
theorem boxFejerSample_gridVectorCharMean_eq_zero (hq : 0 < q) (hF : 0 < F)
    (hFM : 2 * F ≤ M) (a : Fin T → ZMod M) (ha : a ∉ gridFrequencyBox F T) :
    (boxFejerSample T hq hF (by omega : F ≤ M)).gridVectorCharMean (boxFejerGrid q) a = 0 := by
  rw [boxFejerSample_gridVectorCharMean, fejerDitherSpectrum_eq_zero hF hFM a ha, mul_zero]

/-- One nonzero frequency divisible by `s₀` kills the product box coefficient
(Lemma and Proposition).
-/
theorem boxDitherSpectrum_eq_zero_of_dvd {s₀ : ℕ} (hq : 0 < q) (hM : q * s₀ = M)
    (a : Fin T → ZMod M) (j : Fin T) (hj0 : (a j).valMinAbs ≠ 0)
    (hjM : |(a j).valMinAbs| < (M : ℤ)) (hjdiv : (s₀ : ℤ) ∣ (a j).valMinAbs) :
    boxDitherSpectrum hq a = 0 := by
  unfold boxDitherSpectrum
  apply prod_eq_zero (mem_univ j)
  rw [← ZMod.coe_valMinAbs (a j)]
  exact boxSample_gridCharMean_int hq hM _ hj0 hjM hjdiv

end LambertDigits.Averages

import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.DitherProbability
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.FejerBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Lower

/-! # The dither probability estimate for the actual real code

The real noise consists of the centered representatives of the independent box
and Fejér samples. The code is exactly the finite-grid box code, even though the
arithmetic phase is real-valued. Consequently the probability and entropy bounds
refer to the true perturbed code in Proposition.
-/

namespace LambertDigits.Averages

variable {M T q F : ℕ} [NeZero M]

/-- Real representatives of the independent box and Fejér noises.
-/
noncomputable def boxFejerReal (q : ℕ)
    (p : (Fin T → Fin q) × (Fin T → ZMod M)) : Fin T → ℝ :=
  fun j => boxReal M q (p.1 j) + fejerReal (p.2 j)

/-- The actual real phase with its independent dither.
-/
noncomputable def discreteDitherReal {ι : Type*} (A : ι → Fin T → ℝ)
    (p : ι × ((Fin T → Fin q) × (Fin T → ZMod M))) : Fin T → ℝ :=
  A p.1 + boxFejerReal q p.2

/-- Exact equality between the true dithered code and the finite box code. The real phase is not assumed to lie on the grid.
-/
theorem gridCode_discreteDitherReal_eq {ι : Type*} {s₀ : ℕ}
    (hq : 0 < q) (hs₀ : 0 < s₀) (hM : q * s₀ = M)
    (A : ι → Fin T → ℝ) (p : ι × ((Fin T → Fin q) × (Fin T → ZMod M))) :
    gridCode s₀ (discreteDitherReal A p) = gridBoxCode q (discreteDitherGrid A p) := by
  subst M
  funext j
  let k : ℤ := (p.2.1 j : ℕ) - (q / 2 : ℕ) + (p.2.2 j).valMinAbs
  have hk : boxReal (q * s₀) q (p.2.1 j) + fejerReal (p.2.2 j) =
      (k : ℝ) / (q * s₀ : ℕ) := by
    simp only [boxReal, fejerReal, k, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  change digit s₀ (A p.1 j + (boxReal (q * s₀) q (p.2.1 j) + fejerReal (p.2.2 j))) = _
  rw [hk, digit_add_grid_eq_box hq hs₀]
  change (((⌊(q * s₀ : ℕ) * A p.1 j⌋ + k : ℤ) : ZMod (q * s₀)).val) / q =
    (((roundedGrid (M := q * s₀) (A p.1) + boxFejerGrid (M := q * s₀) q p.2) j).val) / q
  congr 2
  simp only [k, roundedGrid, boxFejerGrid, Pi.add_apply, boxGrid, Int.cast_add,
    Int.cast_sub, Int.cast_natCast, ZMod.coe_valMinAbs]

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- **True-code probability bound in the discrete repair of Proposition.**
The arithmetic characteristic-function estimate is explicit; all smoothing,
rounding, finite Fourier and exact code-transport steps are included.
-/
theorem dither_gridCode_law_le_eleven_eighths {s₀ : ℕ} (hq : 0 < q) (hs₀ : 0 < s₀)
    (hM : q * s₀ = M) (hF : 0 < F) (hFM : 2 * F ≤ M) (A : ι → Fin T → ℝ)
    (hmesh : 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T ≤ M)
    (hsmall : ∀ (a : Fin T → ZMod M), a ∈ gridFrequencyBox F T →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * F : ℕ) : ℝ) ^ T)) (c : Fin T → ℕ) :
    (S.dither T hq hF (by omega : F ≤ M)).law
      (fun p => gridCode s₀ (discreteDitherReal A p)) c ≤
        (11 / 8 : ℝ) / (s₀ : ℝ) ^ T := by
  simp_rw [gridCode_discreteDitherReal_eq hq hs₀ hM]
  exact S.dither_gridBox_law_le_eleven_eighths hq hs₀ hM hF hFM A hmesh hsmall c

/-- The true smoothed code has entropy at least `T log₂ s₀ - 1`, under the
arithmetic characteristic-function estimate of Proposition.
-/
theorem dither_gridCode_H_ge {s₀ : ℕ} (hq : 0 < q) (hs₀ : 0 < s₀)
    (hM : q * s₀ = M) (hF : 0 < F) (hFM : 2 * F ≤ M) (A : ι → Fin T → ℝ)
    (hmesh : 16 * Real.pi * T * F * ((2 * F : ℕ) : ℝ) ^ T ≤ M)
    (hsmall : ∀ (a : Fin T → ZMod M), a ∈ gridFrequencyBox F T →
      a ≠ 0 → boxDitherSpectrum hq a ≠ 0 →
      ‖S.phaseVectorMean A (fun j => (a j).valMinAbs)‖ ≤
        1 / (4 * ((2 * F : ℕ) : ℝ) ^ T)) :
    T * Real.logb 2 s₀ - 1 ≤ (S.dither T hq hF (by omega : F ≤ M)).H
      (fun p => gridCode s₀ (discreteDitherReal A p)) := by
  apply H_ge_logb_pow_sub_one_of_law_le _ _ hs₀
  exact S.dither_gridCode_law_le_eleven_eighths hq hs₀ hM hF hFM A hmesh hsmall

end Sample

end LambertDigits.Averages

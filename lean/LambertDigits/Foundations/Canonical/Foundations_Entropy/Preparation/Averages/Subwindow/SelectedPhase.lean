import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseUniform
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.FrequencyBudget

/-!
# Arithmetic phase control at the selected polynomial parameters

The degree-six cutoff satisfies the exact band-CRT inequality. The enlarged
integer accuracy leaves more than the required finite Fourier margin. All
phase estimates therefore hold with one threshold before the residue class
and the grid frequency are chosen.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The concrete parameter choices meet the complete phase hypothesis of
Proposition, uniformly in the residue class and grid frequency. The only
arithmetic inputs are the prime bound and divergence of active reciprocals.
-/
theorem exists_selected_subwindow_phase_bound {B D Mgrid q : ℕ} [NeZero Mgrid]
    (hB : 2 ≤ B) (hD : 1 ≤ D) (hℓ : 1 ≤ subwindowLength B D)
    {f : ℕ → ℤ} {M : ℝ} (hM : 0 ≤ M) (hfM : PrimeBound f M)
    (hactive : HasDivergentActivePrimes f) (hq : 0 < q)
    (hgrid : q * subwindowGridBase B D = Mgrid)
    (hFM : subwindowFrequency B D ≤ Mgrid) :
    ∃ N₀ : ℝ, 2 * (Nat.lcmUpto D : ℝ) ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (s : Fin (Nat.lcmUpto D)) (a : Fin (subwindowSize B D) → ZMod Mgrid)
        (hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N),
      a ∈ gridFrequencyBox (subwindowFrequency B D) (subwindowSize B D) → a ≠ 0 →
      boxDitherSpectrum hq a ≠ 0 →
      ‖(progressionSample N (Nat.lcmUpto D) (s : ℕ) (Nat.lcmUpto_pos D) hN).phaseVectorMean
          (subwindowPhaseVector B D (D ^ 3) (subwindowLength B D) f (Nat.lcmUpto D)
            (N ^ (1 / subwindowPrimeCutoff (bandScale bandMertensConstant) D M)) (s : ℕ))
          (fun j => (a j).valMinAbs)‖ ≤
            1 / (4 * ((2 * subwindowFrequency B D : ℕ) : ℝ) ^ subwindowSize B D) := by
  have hG : 1 ≤ subwindowPhaseMass B D M := le_max_left _ _
  have hK : (1 : ℝ) ≤ subwindowAccuracy B D := by
    exact_mod_cast (show 1 ≤ subwindowAccuracy B D from
      (by norm_num : 1 ≤ 4).trans (four_le_subwindowAccuracy B D))
  have hF : 0 < subwindowFrequency B D :=
    Nat.mul_pos (pow_pos (by omega : 0 < B) _) (by omega)
  have hu0 : 0 < subwindowPrimeCutoff (bandScale bandMertensConstant) D M :=
    lt_of_lt_of_le (by norm_num) (ten_le_subwindowPrimeCutoff hD hM)
  have herr := band_accuracy_error_le (subwindowSize B D) (subwindowFrequency B D) hF hG
  have hdL : ∀ d : Fin D, d.val + 1 ∣ Nat.lcmUpto D := by
    intro d
    exact dvd_lcm (mem_Icc.mpr ⟨by omega, by omega⟩)
  apply exists_subwindow_phase_bound hB hℓ (Nat.lcmUpto_pos D) hdL f M
    (subwindowPhaseMass B D M) (subwindowAccuracy B D)
    (subwindowPrimeCutoff (bandScale bandMertensConstant) D M) hfM hactive hG hK
    (le_max_right _ _) (subwindowPrimeCutoff_ge_band hD hM) hu0 hF hq hgrid hFM
  refine herr.trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end LambertDigits.Averages

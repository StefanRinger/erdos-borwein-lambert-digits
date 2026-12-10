import LambertDigits.Foundations.Analytic.LiteralRoughShiftWindow
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIRough

/-! weighted rough shifts on the original real source scale.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

open LambertDigits.Correlation.Construction

/-- Paper: as:rough.
The printed progression-masked estimate, with an absolute constant and threshold.
This finite adapter is stronger in three harmless respects: it uses only
one-boundedness, does not bound the modulus, and does not need the common
z-residue hypothesis when the upper function is SI-good.
-/
theorem literalWeightedRoughShifts :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (Z : Finset ℕ) (c : ℕ → ℂ) (D h ℓ : ℕ),
      ∀ [NeZero ℓ], ∀ b : ZMod ℓ, ∀ (Y B₀ x η : ℝ),
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 0 ≤ B₀ → η ≤ 1 →
      Real.exp (L ^ (1000 : ℝ)) ≤ x →
      Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2 * L) →
      x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (∀ z ∈ Z, ‖c z‖ ≤ 1) →
      ((∀ α : ℝ, originalShortIntervalSum f D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
        (∀ α : ℝ, originalShortIntervalSum g D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ))) →
      ‖positivePrefix
        (weightedRoughShiftProfile (progressionSequence f ℓ b) g Z c h) ⌊Y⌋₊ /
          (Y : ℂ)‖ ≤ C * (1 + B₀) * (1 + (h : ℝ)) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hfourier⟩ := si_weighted_rough_fourier
  refine ⟨12 * (1 + U * V), by positivity, ?_⟩
  filter_upwards [hfourier, eventually_ge_atTop (10 : ℝ)] with L hfourier hL
  intro f g hf hg Z c D h ℓ _ b Y B₀ x η hhpos hh hB₀ hη hx hDlo hDhi hYlo hYhi hZ hc hsi
  have hwindow := roughShiftPhysicalWindow L x η Y hL hx hη hYlo
  have hDp : 0 < D := by
    have he : (0 : ℝ) < (D : ℝ) :=
      (div_pos (Real.exp_pos _) (show (0 : ℝ) < 2 by norm_num)).trans_le hDlo
    exact_mod_cast he
  have hshort' :
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊,
        ‖shortWindowSum (progressionSequence f ℓ b) D α (v + 1)‖) ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
      (∀ α : ℝ, (∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum g D α (v + 1)‖) ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) := by
    rcases hsi with hleft | hright
    · exact Or.inl (fun α => si_progression_short_windows f D ⌊Y⌋₊ ℓ b _ hleft α)
    · exact Or.inr hright
  have hF := hfourier D h hDlo hhpos Z c hZ hc
  have hb := si_weighted_rough_real_origin (progressionSequence f ℓ b) g
    (hf.progressionSequence ℓ b) hg Z c D h hDp Y L U V B₀
    hwindow.2 (by linarith) hU.le hV.le hB₀ hh
    (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩) hc
    (rough_shift_ratio L hL D ⌊Y⌋₊ hDhi hwindow.1) hF.1 hF.2 hshort'
  calc
    _ ≤ 6 * (1 + U * V) * (1 + B₀) * (2 * (h : ℝ) + 1) *
        L ^ (-21 / 20 : ℝ) := hb
    _ ≤ 6 * (1 + U * V) * (1 + B₀) * (2 * (1 + (h : ℝ))) *
        L ^ (-21 / 20 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

#print axioms literalWeightedRoughShifts
end LambertDigits.Foundations.Analytic

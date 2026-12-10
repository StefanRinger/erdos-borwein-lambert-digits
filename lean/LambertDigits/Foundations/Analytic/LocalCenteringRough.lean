import LambertDigits.Foundations.Analytic.LiteralRoughShiftKernel
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIRoughProgression

/-! SI is used only at the consumed pair `(D,Y)`. -/
noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- Paper: as:parametric, the phased rough estimate
uses the original short-interval bound only at this one actual pair.
-/
theorem localPhasedRoughAt :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (D h ℓ : ℕ), ∀ [NeZero ℓ], ∀ (b : ZMod ℓ) (Y B₀ x η : ℝ)
        (Z : Finset ℕ),
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 0 ≤ B₀ → η ≤ 1 →
      Real.exp (L ^ (1000 : ℝ)) ≤ x →
      Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2 * L) →
      x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      ((∀ α : ℝ, originalShortIntervalSum f D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
        (∀ α : ℝ, originalShortIntervalSum g D Y α ≤
          B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ))) →
      ‖positivePrefix (phasedRoughProfile f g ℓ b Z h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
        (ℓ : ℝ) * C * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨C, hC, hrough⟩ := literalWeightedRoughShifts
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrough, eventually_ge_atTop (1 : ℝ)] with L hrough hL
  intro f g hf hg D h ℓ _ b Y B₀ x η Z hhpos hh hB hη hx hDlo hDhi hYlo hYhi hZ hsi
  have hD : 0 < D := by
    have hDr : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hDlo
    exact_mod_cast hDr
  have hc : ∀ z ∈ Z, ‖dilationPhase f g z‖ ≤ 1 := by
    intro z hz
    have hzpos : 0 < z := hD.trans_le (hZ z hz).1
    simp only [dilationPhase, norm_star, norm_mul]
    simpa only [one_mul] using mul_le_mul (hf z hzpos) (hg z hzpos)
      (norm_nonneg _) zero_le_one
  have hb : ‖positivePrefix (phasedRoughProfile f g ℓ b Z h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
      (ℓ : ℝ) * (C * (1 + B₀) * (1 + (h : ℝ)) * L ^ (-21 / 20 : ℝ)) := by
    apply si_phased_rough_fibre_bound
    intro t
    exact hrough f g hf hg (Z.filter (fun z : ℕ => (z : ZMod ℓ) = t))
      (dilationPhase f g) D h ℓ (b * t) Y B₀ x η hhpos hh hB hη hx
      hDlo hDhi hYlo hYhi
      (fun z hz => hZ z (mem_filter.mp hz).1)
      (fun z hz => hc z (mem_filter.mp hz).1) hsi
  apply hb.trans
  calc
    _ ≤ (ℓ : ℝ) * (C * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ℓ)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg h]
    _ = _ := by ring

#print axioms localPhasedRoughAt
end LambertDigits.Foundations.Analytic

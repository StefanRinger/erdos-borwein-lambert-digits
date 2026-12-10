/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIRough
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedDilation

/-! # The rough-sum step with phases and a residue class depending on z
-/

namespace LambertDigits.Correlation.Construction

open Finset Filter MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Purely finite summation over fibers, with the real denominator Y unchanged. -/
lemma si_phased_rough_fibre_bound (f g : ℕ → ℂ) (ℓ : ℕ) [NeZero ℓ]
    (b : ZMod ℓ) (Z : Finset ℕ) (h : ℕ) (Y K : ℝ)
    (hbound : ∀ t : ZMod ℓ,
      ‖positivePrefix
        (weightedRoughShiftProfile (progressionSequence f ℓ (b * t)) g
          (Z.filter (fun z : ℕ => (z : ZMod ℓ) = t)) (dilationPhase f g) h)
          ⌊Y⌋₊ / (Y : ℂ)‖ ≤ K) :
    ‖positivePrefix (phasedRoughProfile f g ℓ b Z h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
      (ℓ : ℝ) * K := by
  rw [phasedRoughProfile_prefix_partition, sum_div]
  calc
    _ ≤ ∑ t : ZMod ℓ,
        ‖positivePrefix
          (weightedRoughShiftProfile (progressionSequence f ℓ (b * t)) g
            (Z.filter (fun z : ℕ => (z : ZMod ℓ) = t)) (dilationPhase f g) h)
            ⌊Y⌋₊ / (Y : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _t : ZMod ℓ, K := sum_le_sum (fun t _ => hbound t)
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- An absolute rough-sum theorem for the residue class v=b*z modulo ℓ
that occurs after dilation. The threshold for L precedes all functions,
moduli, shifts, windows, and finite sets. The conditions on D and Y
are exactly the short-interval hypotheses used here. -/
theorem si_phased_rough_from_si :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
      ∀ (D h ℓ : ℕ), ∀ [NeZero ℓ], ∀ (b : ZMod ℓ) (Y B₀ x η : ℝ)
        (Z : Finset ℕ),
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) → 2 ≤ Y → 0 ≤ B₀ →
      Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2 * L) →
      (D : ℝ) / ⌊Y⌋₊ ≤ L ^ (-21 / 20 : ℝ) →
      x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      (∀ z ∈ Z, D ≤ z ∧ z < D + D ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖positivePrefix (phasedRoughProfile f g ℓ b Z h) ⌊Y⌋₊ / (Y : ℂ)‖ ≤
        (ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ) := by
  obtain ⟨U, V, hU, hV, hFourier⟩ := si_weighted_rough_fourier
  refine ⟨6 * (1 + U * V), by positivity, ?_⟩
  filter_upwards [hFourier, eventually_ge_atTop (1 : ℝ)] with L hFourier hL
  intro f g hf hg D h ℓ _ b Y B₀ x η Z hhpos hh hY hB₀ hDlo hDhi hratio
    hYlo hYhi hZ hsi
  have hD : 0 < D := by
    have hDr : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hDlo
    exact_mod_cast hDr
  have hc : ∀ z ∈ Z, ‖dilationPhase f g z‖ ≤ 1 := by
    intro z hz
    have hzpos : 0 < z := hD.trans_le (hZ z hz).1
    simp only [dilationPhase, norm_star, norm_mul]
    simpa only [one_mul] using mul_le_mul (hf z hzpos) (hg z hzpos)
      (norm_nonneg _) zero_le_one
  calc
    _ ≤ (ℓ : ℝ) *
        (6 * (1 + U * V) * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ)) := by
      apply si_phased_rough_fibre_bound
      intro t
      have hZt : ∀ z ∈ Z.filter (fun z : ℕ => (z : ZMod ℓ) = t),
          D ≤ z ∧ z < D + D ∧
            HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z :=
        fun z hz => hZ z (mem_filter.mp hz).1
      have hct : ∀ z ∈ Z.filter (fun z : ℕ => (z : ZMod ℓ) = t),
          ‖dilationPhase f g z‖ ≤ 1 :=
        fun z hz => hc z (mem_filter.mp hz).1
      have hFt := hFourier D h hDlo hhpos _ (dilationPhase f g) hZt hct
      have hsit : ShortIntervalCondition B₀ L x η (progressionSequence f ℓ (b * t)) ∨
          ShortIntervalCondition B₀ L x η g := by
        rcases hsi with hfsi | hgsi
        · exact Or.inl (shortIntervalCondition_progression hfsi ℓ (b * t))
        · exact Or.inr hgsi
      exact si_weighted_rough_from_si (progressionSequence f ℓ (b * t)) g
        (hf.progressionSequence ℓ (b * t)) hg _ (dilationPhase f g) D h hD
        Y L U V B₀ x η hY hL hU.le hV.le hB₀ hh
        (fun z hz => ⟨(hZt z hz).1, (hZt z hz).2.1⟩) hct hratio
        hFt.1 hFt.2 hsit hDlo hDhi hYlo hYhi
    _ = _ := by ring

end LambertDigits.Correlation.Construction

/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIBasic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WindowPolynomialBounds

/-! # Discrete short-interval bounds under a fixed progression mask
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

theorem si_progression_short_windows (f : ℕ → ℂ) (D N ℓ : ℕ) [NeZero ℓ]
    (a : ZMod ℓ) (K : ℝ)
    (hK : ∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum f D α (v + 1)‖) ≤ K)
    (α : ℝ) :
    (∑ v ∈ range N, ‖shortWindowSum (progressionSequence f ℓ a) D α (v + 1)‖) ≤ K := by
  calc
    _ = ∑ v ∈ range N, ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
        if (n : ZMod ℓ) = a then f n * additiveCharacter α n else 0‖ := by
      apply sum_congr rfl
      intro v _
      rw [← norm_shortExponentialSum_eq_window, shortExponentialSum_at_nat]
      simp only [progressionSequence, ite_mul, zero_mul]
    _ ≤ ∑ v ∈ range N, (ℓ : ℝ)⁻¹ * ∑ j : ZMod ℓ,
        ‖∑ n ∈ Icc (v + 2) (v + 1 + D),
          f n * additiveCharacter (α + (j.val : ℝ) / ℓ) n‖ :=
      sum_le_sum (fun v _ => norm_progression_fourier_le _ f ℓ a α)
    _ = (ℓ : ℝ)⁻¹ * ∑ j : ZMod ℓ, ∑ v ∈ range N,
        ‖shortWindowSum f D (α + (j.val : ℝ) / ℓ) (v + 1)‖ := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro v _
      rw [← norm_shortExponentialSum_eq_window, shortExponentialSum_at_nat]
    _ ≤ (ℓ : ℝ)⁻¹ * ∑ _j : ZMod ℓ, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun j _ => hK _)
    _ = K := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
      field_simp

theorem si_forward_windows (f : ℕ → ℂ) (D N : ℕ) (K : ℝ)
    (hK : ∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum f D α (v + 1)‖) ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range N, ‖forwardWindowPolynomial f D (v + 1) θ‖) ≤ K := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa only [forwardWindowPolynomial_at_real] using hK α

theorem si_forward_progression_windows (f : ℕ → ℂ) (D N ℓ : ℕ) [NeZero ℓ]
    (a : ZMod ℓ) (K : ℝ)
    (hK : ∀ α : ℝ, (∑ v ∈ range N, ‖shortWindowSum f D α (v + 1)‖) ≤ K)
    (θ : AddCircle (1 : ℝ)) :
    (∑ v ∈ range N,
      ‖forwardWindowPolynomial (progressionSequence f ℓ a) D (v + 1) θ‖) ≤ K :=
  si_forward_windows _ D N K (si_progression_short_windows f D N ℓ a K hK) θ

/-- The short-interval estimate is preserved under a fixed progression
mask. The masked sequence need not be multiplicative: the rough-sum
step uses only its absolute bound and this window estimate. -/
theorem shortIntervalCondition_progression {f : ℕ → ℂ} {B₀ L x η : ℝ}
    (hsi : ShortIntervalCondition B₀ L x η f) (ℓ : ℕ) [NeZero ℓ] (a : ZMod ℓ) :
    ShortIntervalCondition B₀ L x η (progressionSequence f ℓ a) := by
  intro D hDlo hDhi Y hYlo hYhi α
  exact si_progression_short_windows f D ⌊Y⌋₊ ℓ a _
    (fun β => hsi D hDlo hDhi Y hYlo hYhi β) α

end LambertDigits.Correlation.Construction

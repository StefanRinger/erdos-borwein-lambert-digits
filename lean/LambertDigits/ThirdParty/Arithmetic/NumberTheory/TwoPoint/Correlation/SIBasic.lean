/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.Correlation.Interface.Basic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.PublishedInputs
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ShortSumSampling



namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators

noncomputable section

/-- The stronger normalization of the correlation interface implies
the imported multiplicativity convention without an extra hypothesis. -/
theorem unitBoundedMultiplicative_multiplicative {g : ℕ → ℂ}
    (hg : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g) : Multiplicative g := by
  intro m n _ _ hcop
  exact hg.2.2 m n hcop

/-- The imported bound is required only at positive arguments. -/
theorem unitBoundedMultiplicative_oneBounded {g : ℕ → ℂ}
    (hg : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g) : OneBounded g := by
  intro n _
  exact hg.1 n

/-- The two distance conventions agree at the floor of the real cutoff. -/
theorem distQ_eq_squaredDistance (g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t Z : ℝ) :
    LambertDigits.Correlation.Interface.distQ g χ t Z = squaredDistance g (characterTwist χ t) ⌊Z⌋₊ := by
  rfl

/-- The additive phase has the same normalization in both formulations. -/
theorem additiveCharacter_eq_ePhase (α : ℝ) (m : ℕ) :
    additiveCharacter α m = LambertDigits.Correlation.Interface.ePhase (α * (m : ℝ)) := by
  unfold additiveCharacter LambertDigits.Correlation.Interface.ePhase
  congr 1
  push_cast
  ring

/-- The sum in (SI), with v=1,…,⌊Y⌋ and increments m=1,…,D. -/
def originalShortIntervalSum (f : ℕ → ℂ) (D : ℕ) (Y α : ℝ) : ℝ :=
  ∑ v ∈ range ⌊Y⌋₊, ‖shortWindowSum f D α (v + 1)‖

/-- Condition (SI), with explicit η. The application uses η=exp(-J);
this definition does not require that particular choice. -/
def ShortIntervalCondition (B₀ L x η : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ D : ℕ, Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) →
    (D : ℝ) ≤ Real.exp (2 * L) →
    ∀ Y : ℝ, x * Real.exp (-η) ≤ Y → Y ≤ x * Real.exp (2 * L) →
      ∀ α : ℝ,
        originalShortIntervalSum f D Y α ≤ B₀ * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ)

/-- The upper integer cutoff in the short-interval theorem is ⌊Y⌋+1.
The initial phase disappears before the triangle or integral estimate. -/
theorem originalShortIntervalSum_le_integral (f : ℕ → ℂ) (D : ℕ) (Y α : ℝ) :
    originalShortIntervalSum f D Y α ≤ shortExponentialIntegral f (⌊Y⌋₊ + 1) D α := by
  unfold originalShortIntervalSum
  simp_rw [← norm_shortExponentialSum_eq_window]
  exact sum_positive_shortExponentialSum_le f ⌊Y⌋₊ D α

/-- The discrete short-interval kernel with its exact error term. -/
theorem originalShortIntervalSum_of_mrt (hMRT : MRTShortExponentialInput) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℂ), Multiplicative f → OneBounded f →
      ∀ (D : ℕ) (Y M : ℝ), 10 ≤ D → D ≤ ⌊Y⌋₊ + 1 →
      MRTDistanceLowerBound f (⌊Y⌋₊ + 1) D M →
      ∀ α : ℝ,
        originalShortIntervalSum f D Y α ≤
          C * (D : ℝ) * ((⌊Y⌋₊ + 1 : ℕ) : ℝ) *
            (Real.exp (-M / 20) + mrtShortError (⌊Y⌋₊ + 1) D) := by
  obtain ⟨C, hC, hbound⟩ := hMRT
  refine ⟨C, hC, ?_⟩
  intro f hmult hbounded D Y M hD hDY hdist α
  exact (originalShortIntervalSum_le_integral f D Y α).trans
    (hbound (⌊Y⌋₊ + 1) D hD hDY f hmult hbounded M hdist α)

/-- The sole numerical remainder bound in passing from the exact
short-interval kernel to (SI), with all remaining scale hypotheses explicit. -/
theorem originalShortIntervalSum_of_mrt_error
    {C B L Y M : ℝ} {D : ℕ} {f : ℕ → ℂ} {α : ℝ}
    (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hbound : originalShortIntervalSum f D Y α ≤
      C * (D : ℝ) * ((⌊Y⌋₊ + 1 : ℕ) : ℝ) *
        (Real.exp (-M / 20) + mrtShortError (⌊Y⌋₊ + 1) D))
    (herr : Real.exp (-M / 20) + mrtShortError (⌊Y⌋₊ + 1) D ≤
      B * L ^ (-4 / 5 : ℝ))
    (hB : 0 ≤ B * L ^ (-4 / 5 : ℝ)) :
    originalShortIntervalSum f D Y α ≤
      (2 * C * B) * Y * (D : ℝ) * L ^ (-4 / 5 : ℝ) := by
  have hYn : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ Y by linarith)]
  calc
    originalShortIntervalSum f D Y α ≤
        C * (D : ℝ) * ((⌊Y⌋₊ + 1 : ℕ) : ℝ) *
          (B * L ^ (-4 / 5 : ℝ)) :=
      hbound.trans (mul_le_mul_of_nonneg_left herr (by positivity))
    _ ≤ C * (D : ℝ) * (2 * Y) * (B * L ^ (-4 / 5 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left hYn (by positivity)
    _ = _ := by ring

end
end LambertDigits.Correlation.Construction

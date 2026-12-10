import LambertDigits.Digits.Laws.CircleModelBasis
import LambertDigits.Digits.Laws.CylinderMass

/-! # Cylinder bounds and atomlessness for the actual random-series law. -/

open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

theorem binaryCircleLaw_wordMass (ρ : Measure ℕ) (R v : ℕ) :
    binaryWordMass (binaryCircleLaw ρ) R v = binaryWordMass (binaryRawLaw ρ) R v := by
  unfold binaryWordMass
  rw [binaryCircleLaw_eq_map_fract, integral_map (by fun_prop)
    (measurable_binaryWordIndicator R v).aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [binaryWordIndicator, wordCode, Int.fract_fract]
    rfl)

theorem binaryRawLaw_nonneg_ae (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    ∀ᵐ x ∂binaryRawLaw ρ, 0 ≤ x := by
  exact (mem_ae_iff_prob_eq_one measurableSet_Ici).mpr (binaryRawLaw_Ici ρ)

theorem binaryCircleLaw_word_bounds (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpar : ∀ a b : ℕ, b < 2 → p ≤ parityMass ρ a b ∧ parityMass ρ a b ≤ q)
    (R v : ℕ) (hv : v < 2 ^ R) :
    p ^ R ≤ binaryWordMass (binaryCircleLaw ρ) R v ∧
    binaryWordMass (binaryCircleLaw ρ) R v ≤ q ^ R := by
  rw [binaryCircleLaw_wordMass]
  exact binaryWordMass_bounds ρ (binaryRawLaw ρ) (binaryRawLaw_nonneg_ae ρ)
    (binaryRawLaw_head_tail ρ hρ) hp hq hpar R v hv

theorem binaryCircleLaw_nullSingletonClass (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ)
    {p q : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpar : ∀ a b : ℕ, b < 2 → p ≤ parityMass ρ a b ∧ parityMass ρ a b ≤ q) :
    NullSingletonClass (binaryCircleLaw ρ) := by
  exact nullSingletonClass_of_binaryWordMass_bound _ hq0 hq1
    (fun R v hv => (binaryCircleLaw_word_bounds ρ hρ hp hq0 hpar R v hv).2)

theorem binaryCircleLaw_wordMass_eq_Ico (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (R v : ℕ) :
    binaryWordMass (binaryCircleLaw ρ) R v =
      (binaryCircleLaw ρ).real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R)
        (((v : ℝ) + 1) / (2 : ℝ) ^ R)) := by
  rw [binaryWordMass_eq_measure]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hs : ∀ᵐ x ∂binaryCircleLaw ρ, x ∈ Set.Ico (0 : ℝ) 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ico).mpr (binaryCircleLaw_Ico ρ)
  filter_upwards [hs] with x hx
  change (wordCode 2 R x = v) =
    (x ∈ Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R))
  apply propext
  have h := wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)) R v x
  rw [Int.fract_eq_self.mpr hx] at h
  simpa only [Nat.cast_ofNat] using h

end
end LambertDigits.Digits.Laws

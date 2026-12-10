import LambertDigits.Partial.CharacterCaseDefinitions
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The literal reciprocal symmetric-difference tail -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: def:half-character-case (Definition E.17), the complete
real-cutoff tail over the actual prime symmetric difference. -/
def characterMismatchTail (P : Set ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℝ :=
  ∑' p : ℕ, if y < (p : ℝ) then characterMismatchTerm P χ p else 0

/-- Paper: def:half-character-case (Definition E.17), the complete
symmetric-difference tail is nonnegative. -/
theorem characterMismatchTailNonnegative (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y : ℝ) : 0 ≤ characterMismatchTail P χ y := by
  apply tsum_nonneg
  intro p
  split_ifs
  · exact characterMismatchTermNonnegative P χ p
  · exact le_rfl

/-- Paper: def:half-character-case (Definition E.17), any finite
window above the exact real cutoff lies below the full reciprocal tail. -/
theorem characterMismatchFiniteLeTail (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ))
    (y : ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, y < (p : ℝ)) :
    (∑ p ∈ S, characterMismatchTerm P χ p) ≤ characterMismatchTail P χ y := by
  have hnonneg (p : ℕ) : 0 ≤ if y < (p : ℝ) then characterMismatchTerm P χ p else 0 := by
    split_ifs
    · exact characterMismatchTermNonnegative P χ p
    · exact le_rfl
  have hsum : Summable (fun p : ℕ =>
      if y < (p : ℝ) then characterMismatchTerm P χ p else 0) := by
    apply hs.of_norm_bounded
    intro p
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (characterMismatchTermNonnegative P χ p)]
    · simpa only [norm_zero] using characterMismatchTermNonnegative P χ p
  calc
    _ = ∑ p ∈ S, if y < (p : ℝ) then characterMismatchTerm P χ p else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [if_pos (hS p hp)]
    _ ≤ _ := hsum.sum_le_tsum S (fun p _ => hnonneg p)

/-- Paper: def:half-character-case (Definition E.17), the genuine
summable symmetric-difference tail tends to zero as the real cutoff grows. -/
theorem characterMismatchTailTendsto (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ)) :
    Tendsto (characterMismatchTail P χ) atTop (𝓝 0) := by
  have hpoint (p : ℕ) : Tendsto
      (fun y : ℝ => if y < (p : ℝ) then characterMismatchTerm P χ p else 0)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (p : ℝ)] with y hy
    rw [if_neg (not_lt_of_ge hy)]
  have hdom : ∀ᶠ y : ℝ in atTop, ∀ p : ℕ,
      ‖if y < (p : ℝ) then characterMismatchTerm P χ p else 0‖ ≤
        characterMismatchTerm P χ p := by
    apply Eventually.of_forall
    intro y p
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (characterMismatchTermNonnegative P χ p)]
    · simpa only [norm_zero] using characterMismatchTermNonnegative P χ p
  change Tendsto (fun y : ℝ => ∑' p : ℕ,
    if y < (p : ℝ) then characterMismatchTerm P χ p else 0) atTop (𝓝 0)
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence hs hpoint hdom

/-- Paper: def:half-character-case (Definition E.17), every fixed
positive exponent gives a vanishing tail above the literal `lambda X ^ A`. -/
theorem characterMismatchPowerTailTendsto (P : Set ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hs : Summable (characterMismatchTerm P χ))
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun X : ℝ => characterMismatchTail P χ (LambertDigits.Collision.lambda X ^ A))
      atTop (𝓝 0) :=
  (characterMismatchTailTendsto P χ hs).comp
    ((tendsto_rpow_atTop hA).comp LambertDigits.PrimeInputs.lambda_tendsto)

end LambertDigits.Partial

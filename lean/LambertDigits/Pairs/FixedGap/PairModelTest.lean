import LambertDigits.Pairs.FixedGap.DiscreteExpectations
import LambertDigits.Pairs.FixedGap.SkellamExpectations
import LambertDigits.Pairs.FixedGap.ProgressionRounding
import LambertDigits.Sieve.TwoShifts

/-!
# Actual two-site model tests on every progression

The original source marginal of the closed pair coupling is retained.
Bounded tests of its integer difference are compared with the full
independent Poisson pair. Refinement modulo Q uses the true source masses.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the actual difference
Z_b-Z_0 in the finite prime window. -/
def pairDifference (P : Finset ℕ) (b : ℤ) (n : ℕ) : ℤ :=
  ((pairCount P b n).2 : ℤ) - (pairCount P b n).1

/-- Paper: lem:sg-progressions (Lemma C.2), every bounded complex
test is transported under the actual original class normalization. -/
theorem pairDifferenceTestBound {u ξ : ℝ} {Q : ℕ} {P : Finset ℕ}
    {b : ℤ} {a : Fin Q} (C : TwoShiftsPairCoupling u ξ Q P b a)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖((∑ n ∈ probe u Q a, F (pairDifference P b n)) /
        ((probe u Q a).card : ℂ)) -
      poissonDifferenceExpectation (mean P) F‖ ≤ 8 * M / ξ ^ 4 := by
  let d : ℕ × ℕ → ℤ := fun z => (z.2 : ℤ) - z.1
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0)
  have hl : complexExpectation C.law (fun nz => F (pairDifference P b nz.1)) =
      (∑ n ∈ probe u Q a, F (pairDifference P b n)) /
        ((probe u Q a).card : ℂ) :=
    complexExpectationUniform C.law _ C.arith_marginal _ (fun n => hF _)
  have hr : complexExpectation C.law (fun nz => F (d nz.2)) =
      poissonDifferenceExpectation (mean P) F := by
    rw [complexExpectationSecondMarginal C.law _ (fun z => hF (d z))]
    simp_rw [C.poisson_marginal]
    rfl
  rw [← hl, ← hr]
  calc
    _ ≤ (2 * M) * C.law.eventMass
        (fun nz => pairCount P b nz.1 ≠ nz.2) := by
      apply complexExpectationDifferenceEventBound C.law _ _ _
        (fun nz => hF _) (fun nz => hF _)
      intro nz hn
      have he : pairCount P b nz.1 = nz.2 := not_ne_iff.mp hn
      change F (d (pairCount P b nz.1)) = F (d nz.2)
      rw [he]
    _ ≤ (2 * M) * (4 / ξ ^ 4) :=
      mul_le_mul_of_nonneg_left C.error (by positivity)
    _ = 8 * M / ξ ^ 4 := by ring

/-- Paper: lem:sg-progressions (Lemma C.2), the unnormalized class
test carries its exact source cardinality, including the empty-class case. -/
theorem pairDifferenceClassSumBound {u ξ : ℝ} {Q : ℕ} {P : Finset ℕ}
    {b : ℤ} {a : Fin Q} (C : TwoShiftsPairCoupling u ξ Q P b a)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    ‖(∑ n ∈ probe u Q a, F (pairDifference P b n)) -
      ((probe u Q a).card : ℂ) * poissonDifferenceExpectation (mean P) F‖ ≤
        ((probe u Q a).card : ℝ) * (8 * M / ξ ^ 4) := by
  by_cases hc : (probe u Q a).card = 0
  · have hs : probe u Q a = ∅ := Finset.card_eq_zero.mp hc
    simp only [hs, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero, norm_zero,
      le_refl]
  · have hcC : ((probe u Q a).card : ℂ) ≠ 0 := by exact_mod_cast hc
    have he : (∑ n ∈ probe u Q a, F (pairDifference P b n)) -
        ((probe u Q a).card : ℂ) * poissonDifferenceExpectation (mean P) F =
        ((probe u Q a).card : ℂ) *
          (((∑ n ∈ probe u Q a, F (pairDifference P b n)) /
            ((probe u Q a).card : ℂ)) -
              poissonDifferenceExpectation (mean P) F) := by field_simp
    rw [he, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pairDifferenceTestBound C F hF) (Nat.cast_nonneg _)

/-- Paper: lem:sg-progressions (Lemma C.2), the actual pair test
through all Q-classes over a W-class, with no W loss in the model error. -/
theorem progressionPoissonDifferenceTest {u ξ : ℝ} (hu : 0 < u)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q)
    {P : Finset ℕ} {b : ℤ}
    (C : ∀ a : Fin Q, TwoShiftsPairCoupling u ξ Q P b a)
    (s : ℕ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hperiod : Function.Periodic g Q)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    (W : ℝ) / u * ‖(∑ n ∈ initialClass u W s,
      g n * F (pairDifference P b n)) -
      (∑ n ∈ initialClass u W s, g n) *
        poissonDifferenceExpectation (mean P) F‖ ≤
          (1 + (W : ℝ) / u) * (8 * M / ξ ^ 4) := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0)
  exact normalizedProgressionClassError hu hQ hW hWQ s g
    (fun n => F (pairDifference P b n)) (poissonDifferenceExpectation (mean P) F)
    (by positivity) hg hperiod (fun a _ => pairDifferenceClassSumBound (C a) F hF)

/-- Paper: lem:sg-progressions (Lemma C.2), the model mean with the
literal uniform residue-class main coefficient and the explicit Q/u rounding cost. -/
theorem progressionPoissonDifferenceTestWithRounding {u ξ : ℝ} (hu : 0 < u)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q)
    {P : Finset ℕ} {b : ℤ}
    (C : ∀ a : Fin Q, TwoShiftsPairCoupling u ξ Q P b a)
    (s : ℕ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hperiod : Function.Periodic g Q)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    (W : ℝ) / u * ‖(∑ n ∈ initialClass u W s,
      g n * F (pairDifference P b n)) -
      ((u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a) *
        poissonDifferenceExpectation (mean P) F‖ ≤
          (1 + (W : ℝ) / u) * (8 * M / ξ ^ 4) +
            (Q : ℝ) / u * ‖poissonDifferenceExpectation (mean P) F‖ := by
  let B := poissonDifferenceExpectation (mean P) F
  have he : (∑ n ∈ initialClass u W s, g n * F (pairDifference P b n)) -
      ((u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a) * B =
      ((∑ n ∈ initialClass u W s, g n * F (pairDifference P b n)) -
        (∑ n ∈ initialClass u W s, g n) * B) +
      ((∑ n ∈ initialClass u W s, g n) -
        (u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a) * B := by ring
  rw [he]
  calc
    _ ≤ (W : ℝ) / u *
        (‖(∑ n ∈ initialClass u W s, g n * F (pairDifference P b n)) -
          (∑ n ∈ initialClass u W s, g n) * B‖ +
        ‖((∑ n ∈ initialClass u W s, g n) -
          (u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a) * B‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (W : ℝ) / u *
        ‖(∑ n ∈ initialClass u W s, g n * F (pairDifference P b n)) -
          (∑ n ∈ initialClass u W s, g n) * B‖ +
        ((W : ℝ) / u * ‖(∑ n ∈ initialClass u W s, g n) -
          (u / (Q : ℝ) : ℂ) * ∑ a ∈ progressionSubclasses Q W s, g a‖) * ‖B‖ := by
      rw [norm_mul]
      ring
    _ ≤ _ := add_le_add
      (progressionPoissonDifferenceTest hu hQ hW hWQ C s g hg hperiod F hF)
      (mul_le_mul_of_nonneg_right
        (progressionPeriodicRounding hu hQ hW hWQ s g hg hperiod) (norm_nonneg B))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.pairDifferenceTestBound
#print axioms LambertDigits.Pairs.FixedGap.progressionPoissonDifferenceTestWithRounding

import LambertDigits.Pairs.FixedGap.KernelExpectation
import LambertDigits.Pairs.FixedGap.PairModelTest

/-! # The genuine lattice-envelope expectation and its arithmetic transport -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the lattice envelope
is one-bounded, so the existing bounded-test coupling applies literally. -/
theorem gridProfileLeOne {L : ℝ} (hL : 0 < L) (x : ℝ) :
    gridProfile L x ≤ 1 := by
  have h := inverseSquareProfile_antitone hL
    (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show |x| ∈ Set.Ici 0 by simpa using abs_nonneg x) (abs_nonneg x)
  simpa only [gridProfile, inverseSquareProfile, zero_div, add_zero, one_pow, div_one]
    using h

/-- Paper: lem:sg-progressions (Lemma C.2), the envelope under
the actual full Poisson pair costs at most p₀(1+2L). -/
theorem poissonGridEnvelope {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    ‖poissonDifferenceExpectation μ (fun j => (gridProfile L j : ℂ))‖ ≤
      skellamMass μ 0 * (1 + 2 * L) := by
  have hbound (j : ℤ) : ‖(gridProfile L j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L j)]
    exact gridProfileLeOne hL j
  rw [poissonDifferenceExpectation_eq_skellamExpectation hμ _ hbound]
  have hs := (skellamEnvelopeBound hμ (fun j : ℤ => gridProfile L j)
    (fun j => gridProfile_nonneg L j) (gridProfile_int_summable hL)).1
  calc
    _ ≤ ∑' j : ℤ, skellamMass μ j * gridProfile L j := by
      apply tsum_of_norm_bounded hs.hasSum
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (skellamMassNonnegative hμ j), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (gridProfile_nonneg L j)]
    _ ≤ _ := skellamGridEnvelope hμ hL

/-- Paper: lem:sg-progressions (Lemma C.2), a bounded nonnegative
test is transported with the actual progression mass and no Q or W loss. -/
theorem progressionNonnegativeTestBound {u ξ : ℝ} (hu : 0 < u)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q)
    {P : Finset ℕ} {b : ℤ}
    (C : ∀ a : Fin Q, TwoShiftsPairCoupling u ξ Q P b a)
    (s : ℕ) (G : ℤ → ℝ) {M B : ℝ}
    (hG0 : ∀ j, 0 ≤ G j) (hG : ∀ j, G j ≤ M)
    (hB : ‖poissonDifferenceExpectation (mean P) (fun j => (G j : ℂ))‖ ≤ B) :
    (W : ℝ) / u * (∑ n ∈ initialClass u W s,
      G (pairDifference P b n)) ≤ (1 + (W : ℝ) / u) * (B + 8 * M / ξ ^ 4) := by
  let A := initialClass u W s
  let z := poissonDifferenceExpectation (mean P) (fun j => (G j : ℂ))
  have hM : 0 ≤ M := (hG0 0).trans (hG 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have htest := progressionPoissonDifferenceTest hu hQ hW hWQ C s
    (fun _ => 1) (fun _ => by norm_num) (fun _ => by simp)
    (fun j => (G j : ℂ)) (fun j => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG0 j)]
      exact hG j)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at htest
  have hsum : ‖∑ n ∈ A, (G (pairDifference P b n) : ℂ)‖ =
      ∑ n ∈ A, G (pairDifference P b n) := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (fun n _ => hG0 _))]
  have hc : (W : ℝ) / u * (A.card : ℝ) ≤ 1 + (W : ℝ) / u := by
    have hWr : (0 : ℝ) < W := by exact_mod_cast hW
    have hcard := (abs_lt.mp (initial_class_card_error_sharp u W s hu.le hW)).2
    have hcard' : (A.card : ℝ) ≤ u / W + 1 := by dsimp only [A]; linarith
    calc
      _ ≤ (W : ℝ) / u * (u / W + 1) :=
        mul_le_mul_of_nonneg_left hcard' (by positivity)
      _ = _ := by field_simp
  calc
    _ = (W : ℝ) / u * ‖∑ n ∈ A, (G (pairDifference P b n) : ℂ)‖ := by rw [hsum]
    _ ≤ (W : ℝ) / u *
        (‖(∑ n ∈ A, (G (pairDifference P b n) : ℂ)) - (A.card : ℂ) * z‖ +
          ‖(A.card : ℂ) * z‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [sub_add_cancel] using
        norm_add_le ((∑ n ∈ A, (G (pairDifference P b n) : ℂ)) - (A.card : ℂ) * z)
          ((A.card : ℂ) * z)
    _ ≤ (1 + (W : ℝ) / u) * (8 * M / ξ ^ 4) +
        (1 + (W : ℝ) / u) * B := by
      rw [mul_add, norm_mul, Complex.norm_natCast]
      apply add_le_add htest
      calc
        _ ≤ ((W : ℝ) / u * (A.card : ℝ)) * B := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hB0
    _ = _ := by ring

/-- Paper: lem:sg-progressions (Lemma C.2), the actual arithmetic
grid envelope retains the central-mass gain after coupling on Q-classes. -/
theorem progressionGridEnvelope {u ξ L : ℝ} (hu : 0 < u) (hL : 0 < L)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q)
    {P : Finset ℕ} {b : ℤ}
    (C : ∀ a : Fin Q, TwoShiftsPairCoupling u ξ Q P b a) (s : ℕ) :
    (W : ℝ) / u * (∑ n ∈ initialClass u W s,
      gridProfile L (pairDifference P b n)) ≤
        (1 + (W : ℝ) / u) * (skellamMass (mean P) 0 * (1 + 2 * L) + 8 / ξ ^ 4) := by
  have hμ : 0 ≤ mean P := sum_nonneg (fun p hp => by positivity)
  simpa only [mul_one] using progressionNonnegativeTestBound hu hQ hW hWQ C s
    (fun j => gridProfile L j) (fun j => gridProfile_nonneg L j)
    (fun j => gridProfileLeOne hL j) (poissonGridEnvelope hμ hL)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.poissonGridEnvelope
#print axioms LambertDigits.Pairs.FixedGap.progressionNonnegativeTestBound
#print axioms LambertDigits.Pairs.FixedGap.progressionGridEnvelope

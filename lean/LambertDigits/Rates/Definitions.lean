import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.DigitsAlphabet

/-!
# Actual word frequencies and entropy deficits

All entropies are in bits. The definitions are the literal quantities
`π_{Y,r}` and `δ_r(Y)`.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Rates

/-- Entropy deficit of the actual dyadic word sample. -/
def entropyDeficit (a : ℕ → ℕ) (B r : ℕ) (Y : ℝ) : ℝ :=
  1 - empiricalNamesEntropy a r Y / ((r : ℝ) * logb 2 B)

/-- Frequency of a word at every starting position in `(Y,2Y]`. -/
def wordFrequency (a : ℕ → ℕ) (r : ℕ) (Y : ℝ) (w : Fin r → ℕ) : ℝ :=
  imageMass (uniformMass (positions Y)) (name a r) w

theorem name_mem_digitsAlphabet {a : ℕ → ℕ} {B : ℕ}
    (ha : ∀ n, a n < B) (r m : ℕ) : name a r m ∈ digitsAlphabet B r := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_range.mpr (ha _)

theorem word_log_capacity (B r : ℕ) : logb 2 (B ^ r : ℕ) = (r : ℝ) * logb 2 B := by
  rw [Nat.cast_pow, logb_pow]

theorem digit_entropy_pos {B : ℕ} (hB : 2 ≤ B) : 0 < logb 2 B := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  exact div_pos (log_pos hB1) (log_pos one_lt_two)

theorem empirical_word_entropy_bounds {a : ℕ → ℕ} {B : ℕ}
    (ha : ∀ n, a n < B) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    0 ≤ empiricalNamesEntropy a r Y ∧
      empiricalNamesEntropy a r Y ≤ (r : ℝ) * logb 2 B := by
  have h := empirical_entropy_bounds a r (digitsAlphabet B r)
    (name_mem_digitsAlphabet ha r) (le_of_eq (digits_alphabet_card B r)) hY
  rwa [word_log_capacity] at h

theorem entropyDeficit_nonneg {a : ℕ → ℕ} {B r : ℕ} {Y : ℝ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hr : 0 < r) (hY : 1 ≤ Y) :
    0 ≤ entropyDeficit a B r Y := by
  have hp : 0 < (r : ℝ) * logb 2 B :=
    mul_pos (by exact_mod_cast hr) (digit_entropy_pos hB)
  unfold entropyDeficit
  exact sub_nonneg.mpr ((div_le_one hp).mpr (empirical_word_entropy_bounds ha r hY).2)

theorem entropyDeficit_le_one {a : ℕ → ℕ} {B r : ℕ} {Y : ℝ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hr : 0 < r) (hY : 1 ≤ Y) :
    entropyDeficit a B r Y ≤ 1 := by
  unfold entropyDeficit
  have hh := div_nonneg (empirical_word_entropy_bounds ha r hY).1
    (mul_nonneg (Nat.cast_nonneg r) (digit_entropy_pos hB).le)
  linarith

theorem wordFrequency_eq_sample (a : ℕ → ℕ) (r : ℕ) {Y : ℝ}
    (hY : 1 ≤ Y) (w : Fin r → ℕ) :
    wordFrequency a r Y w = (LambertDigits.Averages.dyadicSample Y hY).law (name a r) w := by
  unfold wordFrequency
  rw [uniform_mass_eq_dyadic_sample Y hY, image_mass_sample]

#print axioms entropyDeficit_nonneg

end LambertDigits.Rates

import LambertDigits.Rates.Effective.DigitReflection
import LambertDigits.Rates.WordDyadic
import LambertDigits.Rates.Positions

/-! # Exact reflection of finite word statistics

`thm:rate`, the assertion for the digits of the absolute value.
Every starting position and every normalization is preserved. These
finite statements can be used before any asymptotic or effective bound.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages LambertDigits.Rates
open scoped Classical

namespace LambertDigits.Rates.Effective

/-- `thm:rate`: every real dyadic word frequency of `-x` is exactly
the original frequency of the complementary word, for irrational `x`.
-/
theorem wordFrequency_neg_of_irrational {B r : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (Y : ℝ) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r Y w =
      wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y (complementWord B w) := by
  unfold wordFrequency imageMass
  apply tsum_congr
  intro n
  rw [name_neg_eq_iff hB hx w hw n]

/-- `thm:rate`: ordinary prefixes have the same exact word
complement identity, including words extending past the last start.
-/
theorem prefixWordFrequency_neg_of_irrational {B r : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (N : ℕ) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r N w =
      prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r N (complementWord B w) := by
  have hsets : (range N).filter (fun n => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r n = w) =
      (range N).filter (fun n =>
        name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n = complementWord B w) := by
    apply filter_congr
    intro n _
    exact name_neg_eq_iff hB hx w hw n
  simp only [prefixWordFrequency, hsets]

/-- `thm:rate`: finite empirical word entropy is invariant under
negation of an irrational source, at the same real scale and word length.
-/
theorem empiricalNamesEntropy_neg_of_irrational {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) r Y =
      empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y := by
  rw [empirical_names_entropy_eq_dyadic_sample _ r Y hY,
    empirical_names_entropy_eq_dyadic_sample _ r Y hY]
  have hv (m : ℕ) : ∀ j, name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m j < B :=
    fun _ => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt hB x _
  apply le_antisymm
  · apply (dyadicSample Y hY).H_le_of_determined
    intro i _ j _ he
    rw [name_neg_of_irrational hB hx, name_neg_of_irrational hB hx]
    exact congrArg (complementWord B) he
  · apply (dyadicSample Y hY).H_le_of_determined
    intro i _ j _ he
    rw [name_neg_of_irrational hB hx, name_neg_of_irrational hB hx] at he
    have hh := congrArg (complementWord B) he
    simpa only [complementWord_involutive _ (hv i), complementWord_involutive _ (hv j)] using hh

/-- `thm:rate`: the actual normalized deficit is exactly unchanged
under negation, with no additive or multiplicative error.
-/
theorem entropyDeficit_neg_of_irrational {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (-x)) B r Y =
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B r Y := by
  simp only [entropyDeficit, empiricalNamesEntropy_neg_of_irrational hB hx r hY]

/-- `thm:rate`: the entropy deficit of the absolute value is
exactly the deficit of the original irrational number.
-/
theorem entropyDeficit_abs_of_irrational {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B |x|) B r Y =
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B r Y := by
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0]
  · rw [abs_of_neg (lt_of_not_ge hx0)]
    exact entropyDeficit_neg_of_irrational hB hx r hY

/-- `thm:rate`: a uniform finite dyadic discrepancy bound transfers
to the absolute value with exactly the same bound and scale.
-/
theorem wordFrequency_abs_bound {B r : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (Y ε : ℝ)
    (hbound : ∀ w : Fin r → ℕ, (∀ j, w j < B) →
      |wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y w - 1 / (B : ℝ) ^ r| ≤ ε) :
    ∀ w : Fin r → ℕ, (∀ j, w j < B) →
      |wordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B |x|) r Y w - 1 / (B : ℝ) ^ r| ≤ ε := by
  by_cases hx0 : 0 ≤ x
  · simpa only [abs_of_nonneg hx0] using hbound
  · intro w hw
    rw [abs_of_neg (lt_of_not_ge hx0), wordFrequency_neg_of_irrational hB hx Y w hw]
    exact hbound _ (complementWord_valid hB w)

/-- `thm:rate`: the same exact preservation holds for every
ordinary prefix, and for the complete positive word-length range.
-/
theorem prefixWordFrequency_abs_bound {B r : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : Irrational x) (N : ℕ) (ε : ℝ)
    (hbound : ∀ w : Fin r → ℕ, (∀ j, w j < B) →
      |prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r N w - 1 / (B : ℝ) ^ r| ≤ ε) :
    ∀ w : Fin r → ℕ, (∀ j, w j < B) →
      |prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B |x|) r N w - 1 / (B : ℝ) ^ r| ≤ ε := by
  by_cases hx0 : 0 ≤ x
  · simpa only [abs_of_nonneg hx0] using hbound
  · intro w hw
    rw [abs_of_neg (lt_of_not_ge hx0), prefixWordFrequency_neg_of_irrational hB hx N w hw]
    exact hbound _ (complementWord_valid hB w)

#print axioms wordFrequency_neg_of_irrational
#print axioms prefixWordFrequency_neg_of_irrational
#print axioms empiricalNamesEntropy_neg_of_irrational
#print axioms entropyDeficit_abs_of_irrational
#print axioms wordFrequency_abs_bound
#print axioms prefixWordFrequency_abs_bound

end LambertDigits.Rates.Effective

import LambertDigits.Rates.Definitions
import LambertDigits.Rates.UniformWords

/-! # Actual prefix events at unchanged starting positions

All comparisons retain the full original start-position sample. Consequently
the longer word may exceed the sample length.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages

namespace LambertDigits.Rates

/-- Restriction of a word to a prescribed initial segment. -/
def wordPrefix {r s : ℕ} (hrs : s ≤ r) (w : Fin r → ℕ) : Fin s → ℕ :=
  fun j => w (Fin.castLE hrs j)

/-- A longer actual word event is contained in its prefix event. -/
theorem sample_word_prefix_le (S : Sample ℕ) (a : ℕ → ℕ) {r s : ℕ}
    (hrs : s ≤ r) (w : Fin r → ℕ) :
    S.law (name a r) w ≤ S.law (name a s) (wordPrefix hrs w) := by
  unfold Sample.law
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases mem_filter.mp hn with ⟨hn, hw⟩
    apply mem_filter.mpr ⟨hn, ?_⟩
    funext j
    exact congrFun hw (Fin.castLE hrs j)
  · intro n hn _
    exact S.w_nonneg n (mem_filter.mp hn).1

/-- Prefix domination for literal dyadic word frequencies. -/
theorem wordFrequency_prefix_le (a : ℕ → ℕ) {r s : ℕ}
    (hrs : s ≤ r) {Y : ℝ} (hY : 1 ≤ Y) (w : Fin r → ℕ) :
    wordFrequency a r Y w ≤ wordFrequency a s Y (wordPrefix hrs w) := by
  rw [wordFrequency_eq_sample a r hY, wordFrequency_eq_sample a s hY]
  exact sample_word_prefix_le _ a hrs w

/-- Reference masses decrease with the word length. -/
theorem uniform_word_mass_antitone {B r s : ℕ} (hB : 2 ≤ B) (hrs : s ≤ r) :
    1 / (B : ℝ) ^ r ≤ 1 / (B : ℝ) ^ s := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hB1) _)
    (pow_le_pow_right₀ hB1 hrs)

/-- A discrepancy estimate for the actual prefix controls every longer word. -/
theorem wordFrequency_discrepancy_of_prefix (a : ℕ → ℕ) {B r s : ℕ}
    (hB : 2 ≤ B) (hrs : s ≤ r) {Y ε : ℝ} (hY : 1 ≤ Y)
    (w : Fin r → ℕ)
    (hprefix : |wordFrequency a s Y (wordPrefix hrs w) - 1 / (B : ℝ) ^ s| ≤ ε) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ ε + 1 / (B : ℝ) ^ s := by
  apply prefix_discrepancy_bound
  · rw [wordFrequency_eq_sample a r hY]
    exact Sample.law_nonneg _ _ _
  · exact wordFrequency_prefix_le a hrs hY w
  · positivity
  · exact uniform_word_mass_antitone hB hrs
  · exact hprefix

/-- A uniform short-word estimate and one prefix cutoff give the corrected
constant `15` for every word length, at the original start positions. -/
theorem all_word_frequencies_of_short_bound (a : ℕ → ℕ) {B s : ℕ}
    (hB : 2 ≤ B) (hs : 0 < s) {Y u boundary : ℝ}
    (hY : 1 ≤ Y) (hu : 0 < u) (hboundary : 0 ≤ boundary)
    (hcutoff : 1 / (B : ℝ) ^ s ≤ 1 / u)
    (hshort : ∀ r, 0 < r → r ≤ s → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) →
      |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ 13 / u + boundary)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ 15 / u + boundary := by
  rcases le_total r s with hrs | hsr
  · exact (hshort r hr hrs w hw).trans (add_le_add
      (div_le_div_of_nonneg_right (by norm_num) hu.le) le_rfl)
  · have h := wordFrequency_discrepancy_of_prefix a hB hsr hY w
      (hshort s hs le_rfl (wordPrefix hsr w) (fun j => hw (Fin.castLE hsr j)))
    have hh := h.trans (add_le_add_right hcutoff (13 / u + boundary))
    apply uniform_fifteen_of_short_or_prefix hu hboundary
    convert hh using 1 <;> ring

#print axioms wordFrequency_prefix_le
#print axioms wordFrequency_discrepancy_of_prefix
#print axioms all_word_frequencies_of_short_bound

end LambertDigits.Rates

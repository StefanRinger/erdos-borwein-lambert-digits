import LambertDigits.Rates.WordPrefix
import LambertDigits.Rates.EntropyScale

/-! # The uniform word conclusion from actual finite block mixtures

The input names the finite laws and their discrepancy from the original
position samples. The entropy and position hypotheses are discharged by the
quantitative frame; this module performs the word-length independent finite
information step of the word estimate.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages

namespace LambertDigits.Rates

/-- A short word is compared with one finite mixture at the original scale. -/
theorem word_discrepancy_of_mixture (a : ℕ → ℕ) {B r : ℕ} (hB : 2 ≤ B)
    (p : Law (Fin r → Fin B)) {Y u boundary : ℝ}
    (hu : 0 < u) (hru : (r : ℝ) ≤ u)
    (hbudget : log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) -
      finiteEntropy p.mass) ≤ 6 * log 2 * r / u ^ 2)
    (hclose : ∀ w : Fin r → Fin B,
      |wordFrequency a r Y (fun j => (w j : ℕ)) - p.mass w| ≤ 3 / u + boundary)
    (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ 13 / u + boundary := by
  let v : Fin r → Fin B := fun j => ⟨w j, hw j⟩
  have hc := hclose v
  have he := uniform_word_entropy_bound hB p.mass p.nonneg p.sum_eq_one v hu hru hbudget
  have hv : (fun j => (v j : ℕ)) = w := rfl
  rw [hv] at hc
  have h := (abs_sub_le (wordFrequency a r Y w) (p.mass v)
    (1 / (B : ℝ) ^ r)).trans (add_le_add hc he)
  convert h using 1 <;> ring

/-- The corrected constant `15`, uniformly over all positive word lengths,
from a genuine family of finite mixture laws at the logarithmic cutoff. -/
theorem uniform_words_of_mixture_entropy (a : ℕ → ℕ) {B s : ℕ}
    (hB : 2 ≤ B) (hs : 0 < s) {Y u boundary : ℝ}
    (hY : 1 ≤ Y) (hu : 0 < u) (hsu : (s : ℝ) ≤ u)
    (hboundary : 0 ≤ boundary) (hcutoff : 1 / (B : ℝ) ^ s ≤ 1 / u)
    (hmodels : ∀ r, 0 < r → r ≤ s → ∃ p : Law (Fin r → Fin B),
      log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) - finiteEntropy p.mass) ≤
        6 * log 2 * r / u ^ 2 ∧
      ∀ w : Fin r → Fin B,
        |wordFrequency a r Y (fun j => (w j : ℕ)) - p.mass w| ≤ 3 / u + boundary)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ 15 / u + boundary := by
  refine all_word_frequencies_of_short_bound a hB hs hY hu hboundary hcutoff
    ?_ r hr w hw
  intro k hk hks v hv
  obtain ⟨p, hp, hc⟩ := hmodels k hk hks
  exact word_discrepancy_of_mixture a hB p hu
    ((by exact_mod_cast hks : (k : ℝ) ≤ s).trans hsu) hp hc v hv

/-- The same uniform estimate in the entropy-budget notation. -/
theorem uniform_words_cubic_entropy (a : ℕ → ℕ) {B ell : ℕ}
    (hB : 2 ≤ B) {Y E boundary : ℝ}
    (hY : 1 ≤ Y) (hE : 0 < E) (hsmall : E ≤ 1 / 216)
    (hell : 0 < ell) (hlower : 2 / (ell : ℝ) ≤ E) (hboundary : 0 ≤ boundary)
    (hmodels : ∀ r, 0 < r → 2 * r ≤ ell → (r : ℝ) ≤ inverseEntropyScale E →
      ∃ p : Law (Fin r → Fin B),
        log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) - finiteEntropy p.mass) ≤
          6 * log 2 * r / inverseEntropyScale E ^ 2 ∧
        ∀ w : Fin r → Fin B,
          |wordFrequency a r Y (fun j => (w j : ℕ)) - p.mass w| ≤
            3 / inverseEntropyScale E + boundary)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      15 * E ^ ((1 : ℝ) / 3) + boundary := by
  have hb := entropy_wordCutoff_bounds hB hE hsmall hell hlower
  have h := uniform_words_of_mixture_entropy a hB hb.1 hY
    (inverseEntropyScale_pos hE) hb.2.1 hboundary
    (wordCutoff_mass_le hB (inverseEntropyScale_pos hE))
    (fun k hk hks => hmodels k hk (by omega)
      ((by exact_mod_cast hks : (k : ℝ) ≤ wordCutoff B (inverseEntropyScale E)).trans hb.2.1))
    r hr w hw
  convert h using 1
  rw [← one_div_inverseEntropyScale hE]
  ring

#print axioms word_discrepancy_of_mixture
#print axioms uniform_words_of_mixture_entropy
#print axioms uniform_words_cubic_entropy

end LambertDigits.Rates

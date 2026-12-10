import LambertDigits.Rates.DyadicTransfer

/-! # The literal ordinary word counts and the dyadic rate transfer -/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Averages LambertDigits.Foundations.Entropy

namespace LambertDigits.Rates

/-- Ordinary word frequency, counted at every start position in `range N`. -/
def prefixWordFrequency (a : ℕ → ℕ) (r N : ℕ) (w : Fin r → ℕ) : ℝ :=
  ((range N).filter (fun n => name a r n = w)).card / (N : ℝ)

/-- Literal dyadic word frequencies are averages of their indicator. -/
theorem wordFrequency_eq_indicator_average (a : ℕ → ℕ) (r : ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) (w : Fin r → ℕ) :
    wordFrequency a r Y w =
      (∑ n ∈ dyadicSet Y, if name a r n = w then (1 : ℝ) else 0) /
        (dyadicSet Y).card := by
  unfold wordFrequency
  change imageMass (uniformMass (dyadicSet Y)) (name a r) w = _
  rw [image_mass_uniform _ (dyadicSet_nonempty hY)]
  simp only [positions, dyadicSet, sum_boole]

/-- The quantitative ordinary-prefix conclusion with the printed
`5/sqrt N` boundary term, uniform in the word length. -/
theorem prefixWordFrequency_bound_of_dyadic (a : ℕ → ℕ) {B N r : ℕ}
    (hB : 2 ≤ B) (hN : 1 ≤ N) (w : Fin r → ℕ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hlocal : ∀ Y : ℝ, sqrt N ≤ Y → Y ≤ N →
      |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ ε) :
    |prefixWordFrequency a r N w - 1 / (B : ℝ) ^ r| ≤ ε + 5 / sqrt N := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hc0 : 0 ≤ 1 / (B : ℝ) ^ r := by positivity
  have hc1 : 1 / (B : ℝ) ^ r ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hB1)).trans_eq (by norm_num)
  have hs : 1 ≤ sqrt (N : ℝ) := (le_sqrt (by norm_num) (Nat.cast_nonneg N)).2
    (by exact_mod_cast hN)
  have h := finite_range_discrepancy_sqrt
    (fun n => if name a r n = w then (1 : ℝ) else 0)
    (by intro n; split_ifs <;> norm_num) (by intro n; split_ifs <;> norm_num)
    hN hc0 hc1 hε (fun Y hY hYN => by
      rw [← wordFrequency_eq_indicator_average a r (hs.trans hY) w]
      exact hlocal Y hY hYN)
  simpa only [sum_boole, prefixWordFrequency] using h

/-- Any common local majorant remains common to all ordinary word lengths. -/
theorem all_prefix_word_frequencies_of_dyadic (a : ℕ → ℕ) {B N : ℕ}
    (hB : 2 ≤ B) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ Y : ℝ, sqrt N ≤ Y → Y ≤ N →
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤ ε)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixWordFrequency a r N w - 1 / (B : ℝ) ^ r| ≤ ε + 5 / sqrt N :=
  prefixWordFrequency_bound_of_dyadic a hB hN w hε
    (fun Y hY hYN => hlocal Y hY hYN r hr w hw)

#print axioms wordFrequency_eq_indicator_average
#print axioms prefixWordFrequency_bound_of_dyadic
#print axioms all_prefix_word_frequencies_of_dyadic

end LambertDigits.Rates

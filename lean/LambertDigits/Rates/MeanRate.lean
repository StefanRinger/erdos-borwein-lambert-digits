import LambertDigits.Rates.MeanWords
import LambertDigits.Rates.ArithmeticScales
import LambertDigits.Rates.RealRate
import LambertDigits.Rates.PrefixRate

/-! # The uniform word rate from the actual scalar mean budget -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

/-- The good-dilation size condition follows from the actual block budget. -/
theorem inverseEntropyScale_le_block {E : ℝ} {ell : ℕ}
    (hE : 0 < E) (hell : 0 < ell) (hlo : 2 / (ell : ℝ) ≤ E) :
    inverseEntropyScale E ≤ ell := by
  have hu := inverseEntropyScale_pos hE
  have hc := inverseEntropyScale_block_bound hE hell hlo
  have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  by_cases hu1 : inverseEntropyScale E ≤ 1
  · exact hu1.trans he1
  · have h1 : 1 ≤ inverseEntropyScale E := (lt_of_not_ge hu1).le
    have h2 := mul_nonneg (sub_nonneg.mpr h1) hu.le
    have h3 := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (inverseEntropyScale E))
    nlinarith

/-- A proved mean entropy budget gives a word-length independent rate.
The two small-scale inequalities are the explicit arithmetic remainder
bounds, supplied by the actual scale construction. -/
theorem nat_word_rate_of_mean_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (seq : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hmean : ∀ᶠ Y : ℕ in atTop,
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤ C₀ * budgetWeight (nu d Y))
    (hsmall : ∀ᶠ Y : ℕ in atTop,
      1 / (ell d Y : ℝ) ≤ budgetWeight (nu d Y) ∧
        (ell d Y : ℝ) / Y ≤ budgetWeight (nu d Y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
      (∀ j, w j < B) → |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
        C * wordRate (nu d Y) := by
  let M := max 2 C₀
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨15 * M ^ (1 / 3 : ℝ) + 2, by positivity, ?_⟩
  have hEsmall : ∀ᶠ Y : ℕ in atTop, M * budgetWeight (nu d Y) ≤ 1 / 216 := by
    have hlim := (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul M
    simpa only [mul_zero, Function.comp_apply] using
      hlim.eventually_le_const (by norm_num : M * 0 < (1 / 216 : ℝ))
  filter_upwards [hmean, hsmall, hEsmall,
    (budgetWeight_tendsto_zero.comp (nu_tendsto d)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 4),
    (nu_tendsto d).eventually_gt_atTop 1,
    d.wordLengthNat_tendsto.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ)]
    with Y hm hs hEs hW hν hell hY
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hW0 : 0 < budgetWeight (nu d Y) :=
    mul_pos (rpow_pos_of_pos (activeNu_pos d (Y : ℝ)) _) (log_pos hν)
  have hE : 0 < M * budgetWeight (nu d Y) := mul_pos hM0 hW0
  have hlo : 2 / (ell d Y : ℝ) ≤ M * budgetWeight (nu d Y) := by
    have h := mul_le_mul_of_nonneg_left hs.1 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_right hM2 hW0.le
    simpa only [mul_one_div] using h.trans h2
  have hYell : 4 * (ell d Y : ℝ) ≤ Y := by
    have hh := (div_le_iff₀ hY0).mp (hs.2.trans hW)
    linarith
  have hu := inverseEntropyScale_le_block hE hell hlo
  have hYu : 2 * inverseEntropyScale (M * budgetWeight (nu d Y)) ≤ (Y : ℝ) := by linarith
  have hm' : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      M * budgetWeight (nu d Y) :=
    hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW0.le)
  have hroot : (M * budgetWeight (nu d Y)) ^ (1 / 3 : ℝ) =
      M ^ (1 / 3 : ℝ) * wordRate (nu d Y) := by
    rw [mul_rpow hM0.le hW0.le, wordRate_eq_budget_root hν.le]
  have hWrate : budgetWeight (nu d Y) ≤ wordRate (nu d Y) := by
    rw [wordRate_eq_budget_root hν.le]
    exact self_le_rpow_of_le_one hW0.le (by dsimp only [Function.comp_apply] at hW; linarith)
      (by norm_num)
  intro r hr w hw
  have h := uniform_words_of_mean hB hseq (D_pos d Y) hell hE hEs hlo hYell hYu hm' r hr w hw
  rw [hroot] at h
  have hbound := hs.2.trans hWrate
  apply h.trans
  change 15 * (M ^ (1 / 3 : ℝ) * wordRate (nu d Y)) +
    2 * (ell d Y : ℝ) / Y ≤ _
  calc
    _ = 15 * M ^ (1 / 3 : ℝ) * wordRate (nu d Y) + 2 * ((ell d Y : ℝ) / Y) := by ring
    _ ≤ 15 * M ^ (1 / 3 : ℝ) * wordRate (nu d Y) + 2 * wordRate (nu d Y) := by gcongr
    _ = _ := by ring

/-- The same actual mean budget gives both real-scale and ordinary-prefix
rates, uniformly in every positive word length. -/
theorem real_and_prefix_word_rate_of_mean_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (seq : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hmean : ∀ᶠ Y : ℕ in atTop,
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤ C₀ * budgetWeight (nu d Y))
    (hsmall : ∀ᶠ Y : ℕ in atTop,
      1 / (ell d Y : ℝ) ≤ budgetWeight (nu d Y) ∧
        (ell d Y : ℝ) / Y ≤ budgetWeight (nu d Y)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) → |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
          C * wordRate (activeNu d Y)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r, 0 < r → ∀ w : Fin r → ℕ,
        (∀ j, w j < B) → |prefixWordFrequency seq r N w - 1 / (B : ℝ)^r| ≤
          C * wordRate (prefixNu d.P₀ N) + 5 / sqrt N) := by
  obtain ⟨C,hC,hnat⟩ := nat_word_rate_of_mean_budget d seq hB hseq hC₀ hmean hsmall
  have hreal := real_word_rate_of_nat_word_rate seq d.active_divergence C hnat
  refine ⟨C+2, by linarith, hreal, ?_⟩
  exact prefix_word_rate_of_real_word_rate seq hB d.active_divergence (by linarith) hreal

#print axioms nat_word_rate_of_mean_budget
#print axioms real_and_prefix_word_rate_of_mean_budget
end LambertDigits.Rates.Arithmetic

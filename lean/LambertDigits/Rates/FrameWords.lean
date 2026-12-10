import LambertDigits.Rates.WordPinsker
import LambertDigits.Rates.ShortEntropy
import LambertDigits.Rates.EntropyScale

/-! # The three-term word bound at a good dilation

This retains the exact constants and the bit-to-natural-log conversion in
the word estimate. The word-length independent bound is provided
separately by `FrameUniformWords`.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages

namespace LambertDigits.Rates

private theorem abs_le_three_roots {d A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (h : d ^ 2 ≤ A + B + C) :
    |d| ≤ sqrt A + sqrt B + sqrt C := by
  have ha := sq_sqrt hA
  have hb := sq_sqrt hB
  have hc := sq_sqrt hC
  have hs : 0 ≤ sqrt A + sqrt B + sqrt C := by positivity
  have hh : |d| ^ 2 ≤ (sqrt A + sqrt B + sqrt C) ^ 2 := by
    rw [sq_abs]
    nlinarith [mul_nonneg (sqrt_nonneg A) (sqrt_nonneg B),
      mul_nonneg (sqrt_nonneg A) (sqrt_nonneg C),
      mul_nonneg (sqrt_nonneg B) (sqrt_nonneg C)]
  exact (sq_le_sq₀ (abs_nonneg d) hs).1 hh

/-- The literal good-dilation word estimate with a positive cubic parameter. -/
theorem frame_words_window {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B r : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) (hr : 0 < r)
    {Y E θ : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6)
    (hYell : 4 * (S.ell : ℝ) ≤ Y) (hYnear : 2 / θ ≤ Y)
    (hscale : E = logb 2 B * θ ^ 3)
    (hmean : meanLetterDeficit S a B Y ≤ E)
    (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      (3 + sqrt (3 * (r : ℝ) * log B)) * θ +
      (r : ℝ) * sqrt (log B / S.ell) +
      sqrt ((r : ℝ) * log B * (2 * (S.ell : ℝ) / Y +
        binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B))) := by
  have hb := digit_entropy_pos hB
  have hlB : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hellR : (0 : ℝ) < S.ell := by exact_mod_cast hell
  have hell1 : (1 : ℝ) ≤ S.ell := by exact_mod_cast hell
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hY2 := rate_scale_two_le hθ (by linarith) hYnear
  have hY0 : 0 < Y := by linarith
  obtain ⟨d, hdlo, hdhi, hdef⟩ :=
    exists_good_dilation S hB ha hD hell hθ hθmax hYnear hmean
  let V := S.N Y / (d.val : ℝ)
  have hV0 : 0 < V := hY0.trans_le hdlo
  have hV1 : 1 ≤ V := (by linarith : 1 ≤ Y).trans hdlo
  have hVe : 4 * (S.ell : ℝ) ≤ V := hYell.trans hdlo
  have hlong : entropyDeficit a B S.ell V ≤ 3 * θ ^ 2 := by
    have heq : 3 * E / (θ * logb 2 B) = 3 * θ ^ 2 := by
      rw [hscale]
      field_simp [hθ.ne', hb.ne']
      <;> ring
    exact hdef.trans_eq heq
  let e := 2 * (S.ell : ℝ) / Y
  let eV := 2 * (S.ell : ℝ) / V
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hehalf : e ≤ 1 / 2 := by
    dsimp [e]
    apply (div_le_iff₀ hY0).2
    linarith
  have heV0 : 0 ≤ eV := by dsimp [eV]; positivity
  have heVe : eV ≤ e := div_le_div_of_nonneg_left (by positivity) hY0 hdlo
  have hbin0 : 0 ≤ binEntropy e := binEntropy_nonneg he0 (by linarith)
  have hbin : binEntropy eV ≤ binEntropy e :=
    binEntropy_strictMonoOn.monotoneOn ⟨heV0, by simpa using heVe.trans hehalf⟩
      ⟨he0, by simpa using hehalf⟩ heVe
  have hden : 0 < log 2 * logb 2 B := mul_pos (log_pos one_lt_two) hb
  have hbinfrac : 2 * binEntropy eV / ((r : ℝ) * log 2 * logb 2 B) ≤
      2 * binEntropy e / (log 2 * logb 2 B) := by
    calc
      _ ≤ 2 * binEntropy e / ((r : ℝ) * log 2 * logb 2 B) :=
        div_le_div_of_nonneg_right (by linarith)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_pos one_lt_two).le) hb.le)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden (by nlinarith)
  have hshort := short_deficit hB ha hell hr hVe
  have hdelta : entropyDeficit a B r V ≤ 6 * θ ^ 2 + 2 * (r : ℝ) / S.ell +
      4 * (S.ell : ℝ) / Y + 2 * binEntropy e / (log 2 * logb 2 B) := by
    have hfour : 4 * (S.ell : ℝ) / V ≤ 4 * (S.ell : ℝ) / Y :=
      div_le_div_of_nonneg_left (by positivity) hY0 hdlo
    change _ ≤ 2 * entropyDeficit a B S.ell V + 2 * (r : ℝ) / S.ell +
      4 * (S.ell : ℝ) / V + 2 * binEntropy eV / ((r : ℝ) * log 2 * logb 2 B) at hshort
    linarith
  have hp := word_pinsker_sq hB ha hr hV1 w hw
  have hmul := mul_le_mul_of_nonneg_left hdelta
    (show 0 ≤ (r : ℝ) * log B / 2 by positivity)
  have hquad : (wordFrequency a r V w - 1 / (B : ℝ) ^ r) ^ 2 ≤
      (3 * (r : ℝ) * log B) * θ ^ 2 +
      (r : ℝ) ^ 2 * (log B / S.ell) +
      (r : ℝ) * log B * (2 * (S.ell : ℝ) / Y + binEntropy e / (log 2 * logb 2 B)) := by
    exact hp.trans (hmul.trans_eq (by ring))
  have hroots := abs_le_three_roots (by positivity : 0 ≤ (3 * (r : ℝ) * log B) * θ ^ 2)
    (by positivity : 0 ≤ (r : ℝ) ^ 2 * (log B / S.ell))
    (by positivity : 0 ≤ (r : ℝ) * log B *
      (2 * (S.ell : ℝ) / Y + binEntropy e / (log 2 * logb 2 B))) hquad
  have hrootA : sqrt ((3 * (r : ℝ) * log B) * θ ^ 2) =
      sqrt (3 * (r : ℝ) * log B) * θ := by
    rw [sqrt_mul (by positivity : 0 ≤ 3 * (r : ℝ) * log B), sqrt_sq_eq_abs, abs_of_pos hθ]
  have hrootB : sqrt ((r : ℝ) ^ 2 * (log B / S.ell)) =
      (r : ℝ) * sqrt (log B / S.ell) := by
    rw [sqrt_mul (sq_nonneg (r : ℝ)), sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg r)]
  rw [hrootA, hrootB] at hroots
  have hnear := dyadic_law_near_scale (name a r) hθ hθmax hYnear hdlo hdhi w
  rw [← wordFrequency_eq_sample a r (by linarith : 1 ≤ Y),
    ← wordFrequency_eq_sample a r hV1] at hnear
  have htotal := (abs_sub_le (wordFrequency a r Y w) (wordFrequency a r V w)
    (1 / (B : ℝ) ^ r)).trans (add_le_add hnear hroots)
  convert htotal using 1 <;> dsimp [e] <;> ring

/-- The word-frequency bound with three terms. -/
theorem frame_words {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B r : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) (hr : 0 < r) (hfit : 2 * r ≤ S.ell)
    {Y E : ℝ} (hE : 0 < E) (hsmall : E / logb 2 B ≤ 1 / 216)
    (hYell : 4 * (S.ell : ℝ) ≤ Y)
    (hYu : 2 * inverseEntropyScale (E / logb 2 B) ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E)
    (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      (3 + sqrt (3 * (r : ℝ) * log B)) * (E / logb 2 B) ^ ((1 : ℝ) / 3) +
      (r : ℝ) * sqrt (log B / S.ell) +
      sqrt ((r : ℝ) * log B * (2 * (S.ell : ℝ) / Y +
        binEntropy (2 * (S.ell : ℝ) / Y) / (log 2 * logb 2 B))) := by
  have hb := digit_entropy_pos hB
  have hx : 0 < E / logb 2 B := div_pos hE hb
  let u := inverseEntropyScale (E / logb 2 B)
  have hu : 0 < u := inverseEntropyScale_pos hx
  have hu6 : 6 ≤ u := six_le_inverseEntropyScale hx hsmall
  have hθ : 0 < 1 / u := one_div_pos.mpr hu
  have hθmax : 1 / u ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hu6
  have hYnear : 2 / (1 / u) ≤ Y := by simpa only [one_div, div_inv_eq_mul, u] using hYu
  have hcube : u ^ 3 = (E / logb 2 B)⁻¹ := inverseEntropyScale_cube hx
  have hscale : E = logb 2 B * (1 / u) ^ 3 := by
    rw [div_pow, one_pow, hcube, one_div, inv_inv]
    field_simp
  have h := frame_words_window S hB ha hD hell hr hθ hθmax hYell hYnear hscale hmean w hw
  simpa only [u, one_div_inverseEntropyScale hx] using h

#print axioms frame_words_window
#print axioms frame_words

end LambertDigits.Rates

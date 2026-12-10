import LambertDigits.Rates.BlockPositions
import LambertDigits.Rates.MixtureWords

/-!
# Uniform single-word bound from the quantitative frame

The constant `15` holds simultaneously for every positive word length.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Rates

/-- The exact block mixture at a good scale has the required natural-log budget. -/
theorem blockMixture_budget_of_deficit {a : ℕ → ℕ} {B ell r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hr : 0 < r) (hfit : 2 * r ≤ ell)
    {E θ V : ℝ} (hE : 0 ≤ E) (hθ : 0 < θ) (hV : 1 ≤ V)
    (hdef : entropyDeficit a B ell V ≤ 3 * E / (θ * logb 2 B)) :
    log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) -
      LambertDigits.Averages.finiteEntropy
        (blockMixture a ha ell r V hV (fullBlock_count_bounds hr hfit).1).mass) ≤
      6 * log 2 * r * E / θ := by
  have hq := (fullBlock_count_bounds hr hfit).1
  have hlen := (fullBlock_count_bounds hr hfit).2
  have hqR : (0 : ℝ) < ((ell / r : ℕ) : ℝ) := by exact_mod_cast hq
  have hell : 0 < ell := by omega
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hb := digit_entropy_pos hB
  have hmix := blockMixture_entropy_bound a ha hr hq hV
  have heq : entropyDeficit a B ell V * ((ell : ℝ) * logb 2 B) =
      (ell : ℝ) * logb 2 B - empiricalNamesEntropy a ell V := by
    unfold entropyDeficit
    field_simp [hellR.ne', hb.ne']
  have hmult := mul_le_mul_of_nonneg_right hdef (mul_pos hellR hb).le
  rw [heq] at hmult
  have hright : (3 * E / (θ * logb 2 B)) * ((ell : ℝ) * logb 2 B) =
      3 * (ell : ℝ) * E / θ := by field_simp [hθ.ne', hb.ne']
  rw [hright] at hmult
  have hcross := (le_div_iff₀ hθ).mp (hmix.trans hmult)
  have hlarge := mul_le_mul_of_nonneg_right hlen hE
  have hgap : logb 2 (Fintype.card (Fin r → Fin B)) -
      LambertDigits.Averages.finiteEntropy (blockMixture a ha ell r V hV hq).mass ≤
      6 * (r : ℝ) * E / θ := by
    apply (le_div_iff₀ hθ).mpr
    apply le_of_mul_le_mul_left (a := ((ell / r : ℕ) : ℝ))
    · nlinarith
    · exact hqR
  have hh := mul_le_mul_of_nonneg_left hgap (log_pos one_lt_two).le
  convert hh using 1 <;> ring

/-- The uniform word estimate, with all
mixture, boundary, and prefix inputs proved for the actual word sequence. -/
theorem frame_uniform_words {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) {Y E : ℝ}
    (hE : 0 < E) (hsmall : E ≤ 1 / 216)
    (hlower : 2 / (S.ell : ℝ) ≤ E)
    (hYell : 4 * (S.ell : ℝ) ≤ Y) (hYu : 2 * inverseEntropyScale E ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      15 * E ^ ((1 : ℝ) / 3) + 2 * (S.ell : ℝ) / Y := by
  let u := inverseEntropyScale E
  have hu : 0 < u := inverseEntropyScale_pos hE
  have hu6 : 6 ≤ u := six_le_inverseEntropyScale hE hsmall
  have hθ : 0 < 1 / u := one_div_pos.mpr hu
  have hθmax : 1 / u ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hu6
  have hYnear : 2 / (1 / u) ≤ Y := by simpa only [one_div, div_inv_eq_mul, u] using hYu
  obtain ⟨d, hdlo, hdhi, hdef⟩ :=
    exists_good_dilation S hB ha hD hell hθ hθmax hYnear hmean
  have hY2 := rate_scale_two_le hθ (by linarith) hYnear
  have hV : 1 ≤ S.N Y / (d.val : ℝ) := (by linarith : 1 ≤ Y).trans hdlo
  have hc : u ^ 3 = E⁻¹ := inverseEntropyScale_cube hE
  have hc' : E * u ^ 3 = 1 := by rw [hc, mul_inv_cancel₀ hE.ne']
  have hratio : E / (1 / u) = 1 / u ^ 2 := by
    field_simp [hu.ne']
    nlinarith
  apply uniform_words_cubic_entropy a hB (by linarith) hE hsmall hell hlower
    (by positivity : 0 ≤ 2 * (S.ell : ℝ) / Y) ?_ r hr w hw
  intro k hk hkfit hku
  let p := blockMixture a ha S.ell k (S.N Y / (d.val : ℝ)) hV
    (fullBlock_count_bounds hk hkfit).1
  refine ⟨p, ?_, ?_⟩
  · have hb := blockMixture_budget_of_deficit hB ha hk hkfit hE.le hθ hV hdef
    change _ ≤ 6 * log 2 * k / u ^ 2
    change _ ≤ 6 * log 2 * k * E / (1 / u) at hb
    calc
      _ ≤ _ := hb
      _ = 6 * log 2 * k * (E / (1 / u)) := by ring
      _ = _ := by rw [hratio]; ring
  · intro v
    have hp := blockMixture_positions a ha hk (fullBlock_count_bounds hk hkfit).1
      hθ hθmax hYnear hdlo hdhi v
    change |wordFrequency a k Y (fun j => (v j : ℕ)) - p.mass v| ≤
      3 / u + 2 * (S.ell : ℝ) / Y
    convert hp using 1 <;> ring

#print axioms frame_uniform_words

end LambertDigits.Rates

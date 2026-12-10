import LambertDigits.Rates.Definitions
import LambertDigits.Rates.Positions

/-!
# Quantitative reduction to short words

The averaged shift inequality gives a short-word entropy bound with factors one in the entropy terms.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Rates

/-- The short-word entropy bound with unit coefficients on the entropy terms. -/
theorem short_deficit_strong {a : ℕ → ℕ} {B ell r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hell : 0 < ell) (hr : 0 < r)
    {Y : ℝ} (hY : 4 * (ell : ℝ) ≤ Y) :
    entropyDeficit a B r Y ≤ entropyDeficit a B ell Y + (r : ℝ) / ell +
      2 * (ell : ℝ) / Y + binEntropy (2 * (ell : ℝ) / Y) /
        ((r : ℝ) * log 2 * logb 2 B) := by
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hell1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hY2 : 2 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hb := digit_entropy_pos hB
  let ε : ℝ := 2 * (ell : ℝ) / Y
  have hε : ε ≤ 1 / 2 := by
    dsimp [ε]
    apply (div_le_iff₀ hYpos).mpr
    linarith
  let S := dyadicSample Y (by linarith)
  let err : ℝ := binEntropy ε / log 2 + ε * ((r : ℝ) * logb 2 B)
  have hshift (k : ℕ) (hk : k ∈ range ell) :
      S.H (fun n => name a r (n + k)) ≤ empiricalNamesEntropy a r Y + err := by
    have hkR : (k : ℝ) ≤ ell := by exact_mod_cast (mem_range.mp hk).le
    have ht := dyadic_entropy_shifted a r k (digitsAlphabet B r)
      (name_mem_digitsAlphabet ha r) (le_of_eq (digits_alphabet_card B r)) hY2
      (div_le_div_of_nonneg_right (by linarith : 2 * (k : ℝ) ≤ 2 * ell) hYpos.le) hε
    rw [word_log_capacity] at ht
    have ht' := (le_abs_self _).trans ht
    change _ ≤ _ + err
    dsimp only [S, err] at *
    linarith
  have hs := sum_le_sum hshift
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hword := sequences_entropy_nat S a (range B) (fun n => mem_range.mpr (ha n))
    (K := B) (by simp) (ell := ell) hr
  rw [← empirical_names_entropy_eq_dyadic_sample a ell Y (by linarith)] at hword
  have hmul : (r : ℝ) * empiricalNamesEntropy a ell Y ≤
      (ell : ℝ) * (empiricalNamesEntropy a r Y + err) +
        (r : ℝ) ^ 2 * logb 2 B := hword.trans (add_le_add hs (le_refl _))
  have hd := div_le_div_of_nonneg_right hmul (mul_pos (mul_pos hrR hellR) hb).le
  have hrate : empiricalNamesEntropy a ell Y / ((ell : ℝ) * logb 2 B) ≤
      empiricalNamesEntropy a r Y / ((r : ℝ) * logb 2 B) +
        (r : ℝ) / ell + ε + binEntropy ε / ((r : ℝ) * log 2 * logb 2 B) := by
    convert hd using 1
    · field_simp [hrR.ne', hellR.ne', hb.ne']
    · dsimp [err]
      field_simp [hrR.ne', hellR.ne', hb.ne', (log_pos one_lt_two).ne']
      <;> ring
  unfold entropyDeficit
  dsimp only [ε] at hrate
  linarith

/-- Long-to-short word entropy comparison with explicit constants. -/
theorem short_deficit {a : ℕ → ℕ} {B ell r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hell : 0 < ell) (hr : 0 < r)
    {Y : ℝ} (hY : 4 * (ell : ℝ) ≤ Y) :
    entropyDeficit a B r Y ≤ 2 * entropyDeficit a B ell Y + 2 * (r : ℝ) / ell +
      4 * (ell : ℝ) / Y + 2 * binEntropy (2 * (ell : ℝ) / Y) /
        ((r : ℝ) * log 2 * logb 2 B) := by
  have hell1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hY2 : 2 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hε0 : 0 ≤ 2 * (ell : ℝ) / Y := by positivity
  have hε1 : 2 * (ell : ℝ) / Y ≤ 1 := by
    apply (div_le_one hYp).mpr
    linarith
  have hb0 := binEntropy_nonneg hε0 hε1
  have hdef := entropyDeficit_nonneg hB ha hell (by linarith : 1 ≤ Y)
  have hfrac : 0 ≤ (r : ℝ) / ell := by positivity
  have hbin : 0 ≤ binEntropy (2 * (ell : ℝ) / Y) /
      ((r : ℝ) * log 2 * logb 2 B) :=
    div_nonneg hb0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_pos one_lt_two).le)
      (digit_entropy_pos hB).le)
  have hmain := short_deficit_strong hB ha hell hr hY
  calc
    _ ≤ entropyDeficit a B ell Y + (r : ℝ) / ell +
        2 * (ell : ℝ) / Y + binEntropy (2 * (ell : ℝ) / Y) /
          ((r : ℝ) * log 2 * logb 2 B) := hmain
    _ ≤ 2 * (entropyDeficit a B ell Y + (r : ℝ) / ell +
        2 * (ell : ℝ) / Y + binEntropy (2 * (ell : ℝ) / Y) /
          ((r : ℝ) * log 2 * logb 2 B)) := by linarith
    _ = _ := by ring

#print axioms short_deficit_strong
#print axioms short_deficit

end LambertDigits.Rates

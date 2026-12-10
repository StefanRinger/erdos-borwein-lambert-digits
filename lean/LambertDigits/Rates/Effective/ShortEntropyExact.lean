import LambertDigits.Rates.BlockPositions
import LambertDigits.Rates.ShortEntropy

/-! # Exact remainder charging in short-word entropy

`thm:rate`, equation `eq:rate-deficit`.
The last incomplete block is charged at its actual alphabet entropy.
For `2 * r ≤ ell` there is no additive `2 * r / ell` loss.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages LambertDigits.Rates
open scoped Classical

namespace LambertDigits.Rates.Effective

/-- `thm:rate`, `eq:rate-deficit`:
the exact incomplete-block charge gives a short-word deficit estimate
without an additive word-length ratio, on the printed range `2*r≤ell`.
-/
theorem short_deficit_exact {a : ℕ → ℕ} {B ell r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hell : 0 < ell) (hr : 0 < r)
    (hfit : 2 * r ≤ ell) {Y : ℝ} (hY : 4 * (ell : ℝ) ≤ Y) :
    entropyDeficit a B r Y ≤ 2 * entropyDeficit a B ell Y +
      2 * (ell : ℝ) / Y + binEntropy (2 * (ell : ℝ) / Y) /
        ((r : ℝ) * log 2 * logb 2 B) := by
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hell1 : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hY2 : 2 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hb := digit_entropy_pos hB
  have hq := (fullBlock_count_bounds hr hfit).1
  have hlen := (fullBlock_count_bounds hr hfit).2
  have hqR : (0 : ℝ) < ((ell / r : ℕ) : ℝ) := Nat.cast_pos.mpr hq
  let ε : ℝ := 2 * (ell : ℝ) / Y
  have hε : ε ≤ 1 / 2 := by
    dsimp [ε]
    apply (div_le_iff₀ hYpos).mpr
    linarith
  let S := dyadicSample Y hY1
  let z : ℕ → ℕ → Fin B := fun n k => ⟨a (n + k), ha _⟩
  let err : ℝ := binEntropy ε / log 2 + ε * ((r : ℝ) * logb 2 B)
  have hnames (len k : ℕ) :
      S.H (fun n => wordAt (z n) k len) = S.H (fun n => name a len (n + k)) := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro n _ m _ he
      funext j
      apply Fin.ext
      simpa only [wordAt, z, name, Nat.add_assoc] using congrFun he j
    · apply S.H_le_of_determined
      intro n _ m _ he
      funext j
      have hh := congrArg Fin.val (congrFun he j)
      simpa only [wordAt, z, name, Nat.add_assoc] using hh
  have hshift (j : Fin (ell / r)) :
      S.H (fun n => name a r (n + j.val * r)) ≤ empiricalNamesEntropy a r Y + err := by
    have hk : j.val * r < ell :=
      (Nat.mul_lt_mul_of_pos_right j.isLt hr).trans_le (Nat.div_mul_le_self ell r)
    have hkR : ((j.val * r : ℕ) : ℝ) ≤ ell := by exact_mod_cast hk.le
    have ht := dyadic_entropy_shifted a r (j.val * r) (digitsAlphabet B r)
      (name_mem_digitsAlphabet ha r) (le_of_eq (digits_alphabet_card B r)) hY2
      (div_le_div_of_nonneg_right (by linarith : 2 * ((j.val * r : ℕ) : ℝ) ≤ 2 * ell)
        hYpos.le) hε
    rw [word_log_capacity] at ht
    have ht' := (le_abs_self _).trans ht
    change _ ≤ _ + err
    dsimp only [S, err] at *
    linarith
  have hs := sum_le_sum (s := (univ : Finset (Fin (ell / r)))) (fun j _ => hshift j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hword := full_blocks_entropy S (ell := ell) hr z
  simp_rw [hnames] at hword
  simp only [Nat.add_zero] at hword
  rw [← empirical_names_entropy_eq_dyadic_sample a ell Y hY1] at hword
  have heq : ((ell / r : ℕ) : ℝ) * r + (ell % r : ℕ) = ell := by
    exact_mod_cast (show ell / r * r + ell % r = ell by
      simpa only [Nat.mul_comm] using Nat.div_add_mod ell r)
  have hdef := entropyDeficit_nonneg hB ha hell hY1
  have hdefeq : entropyDeficit a B ell Y * ((ell : ℝ) * logb 2 B) =
      (ell : ℝ) * logb 2 B - empiricalNamesEntropy a ell Y := by
    unfold entropyDeficit
    field_simp [hellR.ne', hb.ne']
  have hlarge := mul_le_mul_of_nonneg_right hlen (mul_nonneg hb.le hdef)
  have hbound : ((ell / r : ℕ) : ℝ) *
      ((r : ℝ) * logb 2 B - empiricalNamesEntropy a r Y) ≤
      2 * ((ell / r : ℕ) : ℝ) * r * logb 2 B * entropyDeficit a B ell Y +
        ((ell / r : ℕ) : ℝ) * err := by
    nlinarith [congrArg (fun x : ℝ => x * logb 2 B) heq]
  have hd := div_le_div_of_nonneg_right hbound (mul_pos (mul_pos hqR hrR) hb).le
  have hnorm : entropyDeficit a B r Y ≤ 2 * entropyDeficit a B ell Y + ε +
      binEntropy ε / ((r : ℝ) * log 2 * logb 2 B) := by
    convert hd using 1
    · unfold entropyDeficit
      field_simp [hqR.ne', hrR.ne', hb.ne']
      <;> ring
    · dsimp only [err]
      field_simp [hqR.ne', hrR.ne', hb.ne', (log_pos one_lt_two).ne']
      <;> ring
  simpa only [ε] using hnorm

#print axioms short_deficit_exact

end LambertDigits.Rates.Effective

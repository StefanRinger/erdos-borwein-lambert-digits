import LambertDigits.Rates.BlockMixture
import LambertDigits.Rates.FiniteVariation

/-! # The sharp Pinsker estimate for a literal word at one scale -/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy

namespace LambertDigits.Rates

/-- Pinsker’s inequality in squared form and with the exact natural-log
coefficient of the actual bit-entropy deficit. -/
theorem word_pinsker_sq {a : ℕ → ℕ} {B r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hr : 0 < r)
    {Y : ℝ} (hY : 1 ≤ Y) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    (wordFrequency a r Y w - 1 / (B : ℝ) ^ r) ^ 2 ≤
      (r : ℝ) * log B / 2 * entropyDeficit a B r Y := by
  letI : NeZero B := ⟨by omega⟩
  let S := dyadicSample Y hY
  let X := finName a ha r
  let p : Law (Fin r → Fin B) := ⟨S.law X, S.law_nonneg X, S.sum_law_univ X⟩
  let q : Law (Fin r → Fin B) := ⟨fun _ => 1 / (Fintype.card (Fin r → Fin B) : ℝ),
    fun _ => by positivity, sum_uniform⟩
  let v : Fin r → Fin B := fun j => ⟨w j, hw j⟩
  have h := sharp_event_sq_le_kl p q (fun _ _ => by positivity) {v}
  simp only [sum_singleton] at h
  have hpv : p.mass v = wordFrequency a r Y w := by
    rw [wordFrequency_eq_sample a r hY]
    exact sample_finName_law S a ha r v
  have hqv : q.mass v = 1 / (B : ℝ) ^ r := by simp [q]
  have hkl : kl p.mass q.mass =
      log 2 * ((r : ℝ) * logb 2 B - empiricalNamesEntropy a r Y) := by
    change finiteKL p.mass (fun _ => 1 / (Fintype.card (Fin r → Fin B) : ℝ)) = _
    rw [finiteKL_uniform_eq_entropy_gap p.mass p.sum_eq_one]
    have hH : LambertDigits.Averages.finiteEntropy p.mass = empiricalNamesEntropy a r Y := by
      rw [← S.H_eq_finiteEntropy X, sample_finName_entropy S a ha r,
        ← empirical_names_entropy_eq_dyadic_sample a r Y hY]
    rw [hH]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow]
  rw [hpv, hqv, hkl] at h
  have hb := digit_entropy_pos hB
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have heq : log 2 * ((r : ℝ) * logb 2 B - empiricalNamesEntropy a r Y) =
      (r : ℝ) * log B * entropyDeficit a B r Y := by
    unfold entropyDeficit
    have hlog : log 2 * logb 2 B = log B := by
      unfold logb
      field_simp [(log_pos one_lt_two).ne']
    field_simp [hrR.ne', hb.ne']
    rw [hlog]
    ring
  rw [heq] at h
  nlinarith

/-- Pinsker’s inequality with its exact square-root constant. -/
theorem word_pinsker {a : ℕ → ℕ} {B r : ℕ}
    (hB : 2 ≤ B) (ha : ∀ n, a n < B) (hr : 0 < r)
    {Y : ℝ} (hY : 1 ≤ Y) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |wordFrequency a r Y w - 1 / (B : ℝ) ^ r| ≤
      sqrt ((r : ℝ) * log B / 2 * entropyDeficit a B r Y) := by
  apply le_sqrt_of_sq_le
  simpa only [sq_abs] using word_pinsker_sq hB ha hr hY w hw

#print axioms word_pinsker_sq
#print axioms word_pinsker

end LambertDigits.Rates

import LambertDigits.Rates.BlockMixture

/-!
# Actual block-mixture positions

The full-block mixture stays within `3θ+2ell/Y` of the original
dyadic sample, uniformly over words and their lengths.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Rates

theorem sample_finName_law_map (S : Sample ℕ) (a : ℕ → ℕ) {B : ℕ}
    (ha : ∀ n, a n < B) (r : ℕ) (f : ℕ → ℕ) (w : Fin r → Fin B) :
    S.law (fun n => finName a ha r (f n)) w =
      S.law (fun n => name a r (f n)) (fun j => (w j : ℕ)) := by
  unfold Sample.law
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro hn
    funext j
    exact congrArg Fin.val (congrFun hn j)
  · intro hn
    funext j
    apply Fin.ext
    exact congrFun hn j

/-- Actual position comparison for the full-block mixture. -/
theorem blockMixture_positions (a : ℕ → ℕ) {B ell r : ℕ}
    (ha : ∀ n, a n < B) (hr : 0 < r) (hq : 0 < ell / r)
    {θ Y V : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6)
    (hY : 2 / θ ≤ Y) (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y)
    (w : Fin r → Fin B) :
    |wordFrequency a r Y (fun j => (w j : ℕ)) -
      (blockMixture a ha ell r V
        (by have := rate_scale_two_le hθ (by linarith) hY; linarith) hq).mass w| ≤
      3 * θ + 2 * (ell : ℝ) / Y := by
  have hY2 := rate_scale_two_le hθ (by linarith) hY
  have hV2 : 2 ≤ V := hY2.trans hYV
  have hYp : 0 < Y := by linarith
  have hVp : 0 < V := by linarith
  have hqR : (0 : ℝ) < ((ell / r : ℕ) : ℝ) := by exact_mod_cast hq
  let PY := (dyadicSample Y (by linarith)).law (name a r) (fun j => (w j : ℕ))
  let f : Fin (ell / r) → ℝ := fun j =>
    (dyadicSample V (by linarith)).law
      (fun n => finName a ha r (n + j.val * r)) w
  have hclose (j : Fin (ell / r)) : |PY - f j| ≤ 3 * θ + 2 * (ell : ℝ) / Y := by
    have hnear := dyadic_law_near_scale (name a r) hθ hθmax hY hYV hV
      (fun j => (w j : ℕ))
    have hshift := dyadic_law_shift hV2 (j.val * r) (name a r) (fun j => (w j : ℕ))
    have hj : j.val * r ≤ ell :=
      (Nat.mul_le_mul_right r j.isLt.le).trans (Nat.div_mul_le_self ell r)
    have hjR : ((j.val * r : ℕ) : ℝ) ≤ ell := by exact_mod_cast hj
    have hshift' : |(dyadicSample V (by linarith)).law (name a r) (fun j => (w j : ℕ)) -
        (dyadicSample V (by linarith)).law
          (fun n => name a r (n + j.val * r)) (fun j => (w j : ℕ))| ≤
          2 * (ell : ℝ) / Y := by
      rw [abs_sub_comm]
      exact hshift.trans ((div_le_div_of_nonneg_right (by linarith) hVp.le).trans
        (div_le_div_of_nonneg_left (by positivity) hYp hYV))
    dsimp [PY, f]
    rw [sample_finName_law_map]
    exact (abs_sub_le _ _ _).trans (add_le_add hnear hshift')
  rw [wordFrequency_eq_sample a r (by linarith), blockMixture_law]
  change |PY - (∑ j, f j) / ((ell / r : ℕ) : ℝ)| ≤ _
  have heq : PY - (∑ j, f j) / ((ell / r : ℕ) : ℝ) =
      (∑ j, (PY - f j)) / ((ell / r : ℕ) : ℝ) := by
    rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hqR.ne']
  rw [heq, abs_div, abs_of_pos hqR]
  calc
    _ ≤ (∑ j, |PY - f j|) / ((ell / r : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hqR.le
    _ ≤ (∑ _j : Fin (ell / r), (3 * θ + 2 * (ell : ℝ) / Y)) /
        ((ell / r : ℕ) : ℝ) := div_le_div_of_nonneg_right
          (sum_le_sum fun j _ => hclose j) hqR.le
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hqR.ne']

/-- A full-block count loses at most a factor two for `2r≤ell`. -/
theorem fullBlock_count_bounds {ell r : ℕ} (hr : 0 < r) (hfit : 2 * r ≤ ell) :
    0 < ell / r ∧ (ell : ℝ) ≤ 2 * ((ell / r : ℕ) : ℝ) * r := by
  have hq : 0 < ell / r := Nat.div_pos (by omega) hr
  refine ⟨hq, ?_⟩
  have heq : ell / r * r + ell % r = ell := by
    simpa [Nat.mul_comm] using Nat.div_add_mod ell r
  have hrem := Nat.mod_lt ell hr
  have hmul : r ≤ ell / r * r := by nlinarith
  exact_mod_cast (show ell ≤ 2 * (ell / r) * r by nlinarith)

#print axioms blockMixture_positions

end LambertDigits.Rates

import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FractionalTail

/-!
# Instantiating the actual fractional far-tail bound for every fixed profile

A positive fractional exponent is constructed from elementary logarithms.
The resulting summability and exceptional-set estimates concern the literal
natural coefficient series and its untouched far tail.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset
open scoped Classical

noncomputable section

theorem exists_small_fractional_exponent {A a : ℝ} (hA : 1 ≤ A) (ha : 1 ≤ a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ A ^ η ≤ 3 / 2 ∧ a ^ η ≤ 2 := by
  let D := 1 + Real.log A + Real.log a
  let η := Real.log (3 / 2 : ℝ) / D
  have hLA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hLa : 0 ≤ Real.log a := Real.log_nonneg ha
  have hD : 0 < D := by dsimp [D]; linarith
  have hL : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hη : 0 < η := div_pos hL hD
  have hLsmall : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hη1 : η ≤ 1 := by
    apply (div_le_iff₀ hD).mpr
    dsimp [D]
    linarith
  have hDη : D * η = Real.log (3 / 2 : ℝ) := by dsimp [η]; field_simp
  have hp (x : ℝ) (hx : 1 ≤ x) (hlog : Real.log x ≤ D) : x ^ η ≤ 3 / 2 := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
    have hm := mul_le_mul_of_nonneg_right hlog hη.le
    rw [hDη] at hm
    exact (Real.exp_le_exp.mpr hm).trans_eq (Real.exp_log (by norm_num))
  refine ⟨η, hη, hη1, hp A hA (by dsimp [D]; linarith), ?_⟩
  exact (hp a ha (by dsimp [D]; linarith)).trans (by norm_num)

theorem profile_series_summable (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A b : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : 1 < b) (hG1 : (G 1 : ℝ) ^ η ≤ 2) (hsmallA : A ^ η ≤ 3 / 2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) :
    Summable (fun n : ℕ => (profileProduct G n : ℝ) / b ^ n) := by
  apply summable_series_of_fractional_prefix (fun n => (profileProduct G n : ℝ))
    (fun n => Nat.cast_nonneg _) hη hη1 (Real.exp_pos _).le hb 1
  intro X hX
  simpa only [realPrefixSum, pow_one] using
    profileProduct_fractional_prefix_le G hG0 hη.le hC hA hG1 hsmallA hgrowth hX

theorem profile_series_summable_of_exponential_growth (G : ℕ → ℕ)
    (hG0 : G 0 = 1) (hG1 : 1 ≤ G 1) {C A b : ℝ}
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hb : 1 < b)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v) :
    Summable (fun n : ℕ => (profileProduct G n : ℝ) / b ^ n) := by
  obtain ⟨η, hη, hη1, hsmallA, hsmallG⟩ := exists_small_fractional_exponent hA
    (show (1 : ℝ) ≤ G 1 by exact_mod_cast hG1)
  exact profile_series_summable G hG0 hη hη1 hC (by linarith) hb hsmallG hsmallA hgrowth

theorem profile_farTail_exception_fraction_le (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ) ^ η ≤ 2) (hsmallA : A ^ η ≤ 3 / 2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v)
    {B N : ℕ} (hB : 2 ≤ B) (hN : 0 < N) (hδ : 0 < δ) (J : ℕ) :
    (((Ioc N (2 * N)).filter
      (fun n => δ < aSeriesFarTail (profileProduct G) B n J)).card : ℝ) / N ≤
      (3 * Real.exp (9 * C ^ η) * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) *
        ((J + 2 : ℕ) : ℝ) ^ 2 / ((B : ℝ) ^ η) ^ J *
          polynomialGeometricConstant ((B : ℝ) ^ η) 2) / δ ^ η := by
  have hpref : ∀ X > 0, realPrefixSum (fun n => (profileProduct G n : ℝ) ^ η) X ≤
      Real.exp (9 * C ^ η) * X * (1 + Real.log X) ^ 1 := by
    intro X hX
    simpa only [realPrefixSum, pow_one] using
      profileProduct_fractional_prefix_le G hG0 hη.le hC hA hG1 hsmallA hgrowth hX
  have hh := dyadic_farTail_exception_fraction_le
    (fun n => (profileProduct G n : ℝ)) (fun n => Nat.cast_nonneg _)
    hη hη1 (Real.exp_pos _).le
    (show (1 : ℝ) < B by exact_mod_cast (show 1 < B by omega)) hδ 1 hpref hN J
  convert! hh using 1
  simp only [pow_one, Nat.reduceAdd]

end
end LambertDigits.Digits.Foundation.Resonant

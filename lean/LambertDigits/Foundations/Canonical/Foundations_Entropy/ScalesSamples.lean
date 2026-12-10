import LambertDigits.Foundations.Canonical.Foundations_Entropy.SamplesEntropyContinuity

/-! # Real scales and shifted names

For the asymptotic framework, the explicit constants 14 and 8 from the
original preparation suffice. They are not presented as the sharper
constants of Lemma. The entire estimate applies to arbitrary
observations; in particular, stationarity is not assumed.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy
open LambertDigits.Averages

theorem near_scale_one_le {θ Y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hY : 4 / θ ≤ Y) : 1 ≤ Y := by
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have h4 := (div_le_iff₀ hθ).mp hY
  have hm := mul_le_mul_of_nonneg_right hθ1 hY0
  nlinarith

/-- Generalization of the existing scale comparison to every observation. -/
theorem dyadic_law_near_scale {α : Type*} [DecidableEq α]
    (X : ℕ → α) {θ Y V : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hY : 4 / θ ≤ Y) (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y) (v : α) :
    |(dyadicSample Y (near_scale_one_le hθ hθ1 hY)).law X v -
      (dyadicSample V ((near_scale_one_le hθ hθ1 hY).trans hYV)).law X v| ≤ 14 * θ := by
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have hθY : 4 ≤ θ * Y := by
    have h := (div_le_iff₀ hθ).mp hY
    nlinarith
  have hY2 : 2 ≤ Y := by
    have h := mul_le_mul_of_nonneg_right hθ1 hY0
    nlinarith
  have hV2 : 2 ≤ V := hY2.trans hYV
  have hlo : ⌊Y⌋ + 1 ≤ ⌊V⌋ + 1 := by
    have h := Int.floor_mono hYV
    omega
  have hhi : ⌊2 * Y⌋ + 1 ≤ ⌊2 * V⌋ + 1 := by
    have h := Int.floor_mono (show 2 * Y ≤ 2 * V by linarith)
    omega
  have hcomp := abs_intervalSample_law_sub_le
    (⌊V⌋ + 1) (⌊2 * V⌋ + 1) (⌊Y⌋ + 1) (⌊2 * Y⌋ + 1)
    (dyadicIntEndpoints_lt hV2) (dyadicIntEndpoints_lt hY2) hlo hhi
    (fun n : ℤ => X n.toNat) v
  rw [← progressionSample_one_law_eq hV2, ← progressionSample_one_law_eq hY2,
    progressionSample_one_law_nat hV2 X v, progressionSample_one_law_nat hY2 X v,
    abs_sub_comm] at hcomp
  have hE :
      (((⌊2 * V⌋ + 1 : ℤ) : ℝ) - (⌊2 * Y⌋ + 1 : ℤ)) +
        (((⌊V⌋ + 1 : ℤ) : ℝ) - (⌊Y⌋ + 1 : ℤ)) ≤ 3 * θ * Y + 2 := by
    push_cast
    nlinarith [Int.floor_le (2 * V), Int.lt_floor_add_one (2 * Y),
      Int.floor_le V, Int.lt_floor_add_one Y]
  have hgap : Y / 2 ≤ ((⌊2 * V⌋ + 1 : ℤ) : ℝ) - (⌊V⌋ + 1 : ℤ) :=
    (by linarith : Y / 2 ≤ V / 2).trans (dyadicInt_length_lower hV2)
  have hgap_pos : 0 < ((⌊2 * V⌋ + 1 : ℤ) : ℝ) - (⌊V⌋ + 1 : ℤ) :=
    lt_of_lt_of_le (by linarith) hgap
  refine hcomp.trans ((div_le_iff₀ hgap_pos).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hgap hθ.le
  nlinarith

/-- Nearby real scales, uniformly in the word length and common alphabet. -/
theorem empirical_entropy_near_scale (a : ℕ → ℕ) (r : ℕ)
    (C : Finset (Fin r → ℕ)) (hnamen : ∀ m, name a r m ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {θ Y V : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hY : 4 / θ ≤ Y)
    (hYV : Y ≤ V) (hV : V ≤ (1 + θ) * Y) :
    |empiricalNamesEntropy a r Y - empiricalNamesEntropy a r V| ≤
      1 + 14 * θ * logb 2 K := by
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have hY1 : 1 ≤ Y := near_scale_one_le hθ hθ1 hY
  have hV1 : 1 ≤ V := hY1.trans hYV
  rw [empirical_names_entropy_eq_dyadic_sample a r Y hY1,
    empirical_names_entropy_eq_dyadic_sample a r V hV1]
  apply samples_entropy_coarse_finite_alphabet _ _ (name a r) (name a r)
    C hnamen hnamen hC
  intro F
  exact dyadic_law_near_scale (fun n => F (name a r n)) hθ hθ1 hY hYV hV true

/-- The sharp small error for shifts; unlike the coarse `1+ε log K`
bound, this one vanishes for fixed short words. -/
theorem dyadic_entropy_shifted (a : ℕ → ℕ) (r k : ℕ)
    (C : Finset (Fin r → ℕ)) (hnamen : ∀ m, name a r m ∈ C)
    {K : ℕ} (hC : C.card ≤ K) {Y ε : ℝ} (hY : 2 ≤ Y)
    (hk : 8 * (k : ℝ) / Y ≤ ε) (hε : ε ≤ 1 / 2) :
    |(dyadicSample Y (by linarith)).H (fun n => name a r (n + k)) -
      empiricalNamesEntropy a r Y| ≤
      binEntropy ε / log 2 + ε * logb 2 K := by
  rw [empirical_names_entropy_eq_dyadic_sample a r Y (by linarith)]
  apply samples_entropy_sharp_finite_alphabet _ _
    (fun n => name a r (n + k)) (name a r) C
    (fun n => hnamen (n + k)) hnamen hC hε
  intro F
  exact (abs_dyadicSample_law_shift_sub_le hY k (fun n => F (name a r n)) true).trans hk

#print axioms empirical_entropy_near_scale
#print axioms dyadic_entropy_shifted

end LambertDigits.Foundations.Entropy

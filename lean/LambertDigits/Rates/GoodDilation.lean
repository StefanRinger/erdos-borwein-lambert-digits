import LambertDigits.Rates.FrameEntropy
import LambertDigits.Rates.Positions

/-!
# A genuine good dilation and the original scale

The selected dilation is retained, together with the actual word law.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Rates

/-- Every summand of the average is nonnegative. -/
theorem letter_deficit_nonneg {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hell : 0 < S.ell) {Y : ℝ} (hY : 1 ≤ Y) (d : ↥(dilations S.D)) :
    0 ≤ logb 2 B - empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ)) / S.ell := by
  have hV : 1 ≤ S.N Y / (d.val : ℝ) :=
    hY.trans (split_framework_scale_ge S (by linarith) d)
  have hellR : (0 : ℝ) < S.ell := by exact_mod_cast hell
  have hb := (empirical_word_entropy_bounds ha S.ell hV).2
  exact sub_nonneg.mpr ((div_le_iff₀ hellR).mpr (by nlinarith))

/-- The selected reading scale is a genuine
dilation and has the stated entropy deficit. -/
theorem exists_good_dilation {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) {E θ Y : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) (hY : 2 / θ ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E) :
    ∃ d : ↥(dilations S.D),
      Y ≤ S.N Y / (d.val : ℝ) ∧ S.N Y / (d.val : ℝ) ≤ (1 + θ) * Y ∧
      entropyDeficit a B S.ell (S.N Y / (d.val : ℝ)) ≤ 3 * E / (θ * logb 2 B) := by
  have hY2 := rate_scale_two_le hθ (by linarith) hY
  have hθ1 : 0 < 1 + θ := by linarith
  let F : ℕ → ℝ := fun d =>
    logb 2 B - empiricalNamesEntropy a S.ell (S.N Y / (d : ℝ)) / S.ell
  let near := Icc ⌈(S.D : ℝ) / (1 + θ)⌉₊ S.D
  have hnear : near.Nonempty := by
    refine ⟨S.D, mem_Icc.mpr ⟨?_, le_rfl⟩⟩
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hθ1).mpr
    have hD0 : (0 : ℝ) ≤ S.D := Nat.cast_nonneg _
    nlinarith
  obtain ⟨d, hd, hmin⟩ := near.exists_min_image F hnear
  have hsubset : near ⊆ dilations S.D :=
    LambertDigits.Averages.octave_near_right_subset hD hθ (by linarith)
  have hdil := hsubset hd
  let d' : ↥(dilations S.D) := ⟨d, hdil⟩
  have hF : ∀ n ∈ dilations S.D, 0 ≤ F n := by
    intro n hn
    exact letter_deficit_nonneg S hB ha hell (by linarith) ⟨n, hn⟩
  have hlocal := deficit_localization hD hθ hθmax F hF (F d) hmin
  have hsum : (∑ n ∈ dilations S.D, F n) / ((dilations S.D).card : ℝ) =
      meanLetterDeficit S a B Y := by
    rw [← Finset.sum_coe_sort (dilations S.D) F]
    rfl
  rw [hsum] at hlocal
  have hfd : F d ≤ 3 * E / θ := hlocal.trans
    (div_le_div_of_nonneg_right (by linarith) hθ.le)
  have hdR : (0 : ℝ) < d := by exact_mod_cast dilatation_pos hdil
  have hdlo : (S.D : ℝ) / (1 + θ) ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hd).1)
  have hdupper : S.N Y / (d : ℝ) ≤ (1 + θ) * Y := by
    apply (div_le_iff₀ hdR).mpr
    have hh := (div_le_iff₀ hθ1).mp hdlo
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ Y by linarith)
    unfold FrameworkScale.N
    nlinarith
  refine ⟨d', split_framework_scale_ge S (by linarith) d', hdupper, ?_⟩
  have hb := digit_entropy_pos hB
  have hellR : (0 : ℝ) < S.ell := by exact_mod_cast hell
  have heq : entropyDeficit a B S.ell (S.N Y / (d : ℝ)) = F d / logb 2 B := by
    unfold entropyDeficit F
    field_simp [hellR.ne', hb.ne']
  change entropyDeficit a B S.ell (S.N Y / (d : ℝ)) ≤ _
  rw [heq]
  calc
    _ ≤ (3 * E / θ) / logb 2 B := div_le_div_of_nonneg_right hfd hb.le
    _ = _ := by ring

/-- The good-dilation inequality, at the original scale. -/
theorem frame_long_deficit {Θ : Type*} (S : FrameworkScale Θ)
    {a : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B) (ha : ∀ n, a n < B)
    (hD : 0 < S.D) (hell : 0 < S.ell) {E θ Y : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) (hY : 2 / θ ≤ Y)
    (hmean : meanLetterDeficit S a B Y ≤ E) :
    entropyDeficit a B S.ell Y ≤ 3 * E / (θ * logb 2 B) + 3 * θ +
      1 / ((S.ell : ℝ) * logb 2 B) := by
  obtain ⟨d, hdlo, hdhi, hdef⟩ := exists_good_dilation S hB ha hD hell hθ hθmax hY hmean
  have he := empirical_entropy_near_scale a S.ell (digitsAlphabet B S.ell)
    (name_mem_digitsAlphabet ha S.ell) (le_of_eq (digits_alphabet_card B S.ell))
    hθ hθmax hY hdlo hdhi
  rw [word_log_capacity] at he
  have hellR : (0 : ℝ) < S.ell := by exact_mod_cast hell
  have hb := digit_entropy_pos hB
  have hlo := (abs_le.mp he).1
  have hdiff : entropyDeficit a B S.ell Y -
      entropyDeficit a B S.ell (S.N Y / (d.val : ℝ)) ≤
        3 * θ + 1 / ((S.ell : ℝ) * logb 2 B) := by
    have hh := div_le_div_of_nonneg_right
      (show empiricalNamesEntropy a S.ell (S.N Y / (d.val : ℝ)) -
        empiricalNamesEntropy a S.ell Y ≤ 1 + 3 * θ * ((S.ell : ℝ) * logb 2 B) by linarith)
      (mul_pos hellR hb).le
    convert hh using 1
    · unfold entropyDeficit
      ring
    · field_simp [hellR.ne', hb.ne']
      <;> ring
  linarith

#print axioms exists_good_dilation
#print axioms frame_long_deficit

end LambertDigits.Rates

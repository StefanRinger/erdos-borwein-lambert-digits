import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.ScaleLocal
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.BoundedCode

/-! # A scale-local entropy bound gives a frequent dyadic copy of every word

One component of a convex entropy average has entropy at least the average.
Finite Pinsker then makes any prescribed word appear with at least half its
uniform probability in one of the finitely many dyadic dilations. The chosen
number of dilations is fixed before the scale tends to infinity.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

/-- A convex finite average has a component at least as large as the average.
-/
theorem exists_ge_of_convex_average {D : ℕ} (hD : 1 ≤ D) (w f : Fin D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d, w d = 1) {c : ℝ}
    (havg : c ≤ ∑ d, w d * f d) : ∃ d, c ≤ f d := by
  obtain ⟨d, _, hmax⟩ := exists_max_image (univ : Finset (Fin D)) f
    ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨d, havg.trans ?_⟩
  calc ∑ i, w i * f i ≤ ∑ i, w i * f d :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i (mem_univ i)) (hw i)
    _ = f d := by rw [← sum_mul, hsum, one_mul]

/-- Positive-length words in a base at least two have positive maximal entropy.
-/
theorem wordCapacity_pos {B r : ℕ} (hB : 2 ≤ B) (hr : 1 ≤ r) :
    0 < (r : ℝ) * logb 2 B := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hlog : 0 < logb 2 B := div_pos (log_pos hBr) Sample.log_two_pos'
  exact mul_pos (by exact_mod_cast (by omega : 0 < r)) hlog

/-- Every entropy tolerance is attained by at least one of finitely many dilated
dyadic laws, eventually uniformly in the scale.
-/
theorem HasScaleLocalMaxEntropy.exists_good_dyadic {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : HasScaleLocalMaxEntropy B α) (r : ℕ) (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ N : ℝ in atTop, ∃ d : Fin D,
      1 ≤ N / (d.val + 1 : ℕ) ∧
        r * logb 2 B - δ ≤ blockEntropy B r
          (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
  have hcap := wordCapacity_pos hB hr
  obtain ⟨D, hD, w, hw, hsum, hev⟩ := h r hr (δ / (r * logb 2 B)) (div_pos hδ hcap)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (D : ℝ)] with N hN hND
  have havg : r * logb 2 B - δ ≤ ∑ d : Fin D, w d *
      blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
    calc r * logb 2 B - δ = (1 - δ / (r * logb 2 B)) * (r * logb 2 B) := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hcap.ne']
      _ ≤ _ := hN
  obtain ⟨d, hd⟩ := exists_ge_of_convex_average hD w _ hw hsum havg
  refine ⟨d, ?_, hd⟩
  have hdpos : (0 : ℝ) < (d.val + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hdpos, one_mul]
  have hdD : ((d.val + 1 : ℕ) : ℝ) ≤ D := by
    exact_mod_cast (show d.val + 1 ≤ D by omega)
  exact hdD.trans hND

/-- If a dyadic word law is sufficiently close to maximal entropy, every given
word has probability at least half its uniform probability.
-/
theorem half_uniform_le_dyadicFreq_of_entropy {B : ℕ} (hB : 0 < B) (r : ℕ)
    (α N : ℝ) (hN : 1 ≤ N) {v : ℕ} (hv : v < B ^ r)
    (hH : r * logb 2 B - (1 / (B : ℝ) ^ r) ^ 2 / (16 * log 2) ≤
      blockEntropy B r (dyadicFreq B r α N)) :
    1 / (2 * (B : ℝ) ^ r) ≤ dyadicFreq B r α N v := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hb := abs_dyadicFreq_sub_uniform_sq_le hB r α N hN hv
  have hg : r * logb 2 B - blockEntropy B r (dyadicFreq B r α N) ≤
      (1 / (B : ℝ) ^ r) ^ 2 / (16 * log 2) := by linarith
  have hm := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4 * log (2 : ℝ))
  have hbound : |dyadicFreq B r α N v - 1 / (B : ℝ) ^ r| ^ 2 ≤
      (1 / (2 * (B : ℝ) ^ r)) ^ 2 := by
    refine hb.trans (hm.trans_eq ?_)
    field_simp [Sample.log_two_pos'.ne']
    ring
  have habs : |dyadicFreq B r α N v - 1 / (B : ℝ) ^ r| ≤ 1 / (2 * (B : ℝ) ^ r) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hbound
  have hsplit : 1 / (B : ℝ) ^ r = 2 * (1 / (2 * (B : ℝ) ^ r)) := by ring
  have hneg := (abs_le.mp habs).1
  rw [hsplit] at hneg
  linarith

/-- Scale-local maximal entropy supplies a frequent dyadic dilation of each
prescribed word at every sufficiently large scale.
-/
theorem HasScaleLocalMaxEntropy.exists_eventually_dyadicFreq_ge_half {B : ℕ}
    (hB : 2 ≤ B) {α : ℝ} (h : HasScaleLocalMaxEntropy B α)
    (r : ℕ) (hr : 1 ≤ r) {v : ℕ} (hv : v < B ^ r) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ N : ℝ in atTop, ∃ d : Fin D,
      1 ≤ N / (d.val + 1 : ℕ) ∧
        1 / (2 * (B : ℝ) ^ r) ≤ dyadicFreq B r α (N / (d.val + 1 : ℕ)) v := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  obtain ⟨D, hD, hev⟩ := h.exists_good_dyadic hB r hr
    (δ := (1 / (B : ℝ) ^ r) ^ 2 / (16 * log 2)) (by positivity)
  refine ⟨D, hD, hev.mono ?_⟩
  rintro N ⟨d, hN, hH⟩
  exact ⟨d, hN, half_uniform_le_dyadicFreq_of_entropy (by omega) r α _ hN hv hH⟩

end LambertDigits.Averages

import LambertDigits.Poisson.Hits.ComplexMean
import LambertDigits.Arithmetic.Model.PositionsTransfer
import LambertDigits.Digits.Laws.Assumptions

/-!
# Complex position comparison and translation of initial windows

The total variation bound is used separately for each d. Only then
is the absolute error averaged over the full half-word family.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The complex version of the exact ceiling pushforward sum. -/
theorem sum_positions_mass_mul_c (N : ℝ) (Q d : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ positionsSupport N d, (positionsMass N Q d m : ℂ) * f m) =
      ∑ n ∈ sample N, (pointMass N Q n : ℂ) * f (coverIndex d n) := by
  apply Complex.ext
  · simpa [Complex.mul_re] using sum_positions_mass_mul N Q d (fun n => (f n).re)
  · simpa [Complex.mul_im] using sum_positions_mass_mul N Q d (fun n => (f n).im)

theorem sum_uniform_positions_mass_mul_c (N : ℝ) (d : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ positionsSupport N d, (uniformPositionsMass N d m : ℂ) * f m) =
      meanFinC (sample (N / d)) f := by
  apply Complex.ext
  · simpa [meanFinC, positionsMean, Complex.mul_re] using
      sum_uniform_positions_mass_mul N d (fun n => (f n).re)
  · simpa [meanFinC, positionsMean, Complex.mul_im] using
      sum_uniform_positions_mass_mul N d (fun n => (f n).im)

/-- Total variation controls complex unit tests with the usual factor two. -/
theorem norm_positionsC_le_TV (N : ℝ) (Q d : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ sample N, (pointMass N Q n : ℂ) * f (coverIndex d n)) -
      meanFinC (sample (N / d)) f‖ ≤ 2 * positionsTV N Q d := by
  rw [← sum_positions_mass_mul_c, ← sum_uniform_positions_mass_mul_c,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ positionsSupport N d,
        ‖(positionsMass N Q d m : ℂ) * f m -
          (uniformPositionsMass N d m : ℂ) * f m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ positionsSupport N d,
        |positionsMass N Q d m - uniformPositionsMass N d m| := by
      apply sum_le_sum
      intro m _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hf m) (abs_nonneg _)).trans_eq (mul_one _)
    _ = _ := by unfold positionsTV; ring

theorem norm_positionsC_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2 * (Q Y : ℝ) ≤ N Y) {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * f (coverIndex d n)) -
      meanFinC (sample (N Y / d)) f‖ ≤ 8 * ((Q Y : ℝ) + D Y) / N Y := by
  have hdN : (d : ℝ) ≤ N Y := by
    calc
      (d : ℝ) ≤ D Y := by exact_mod_cast hdD
      _ ≤ (D Y : ℝ) * Y := le_mul_of_one_le_right (Nat.cast_nonneg _) hY
  simp_rw [total_weight_eq_point_mass]
  exact (norm_positionsC_le_TV (N Y) (Q Y) d f hf).trans
    ((mul_le_mul_of_nonneg_left (positionsTV_le (Q_pos Y) hN hd hdN hdD)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

/-- Translating an integer interval costs two boundary pieces. -/
theorem norm_sum_Ioc_shift_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (A B x : ℕ) (hAB : A ≤ B) :
    ‖(∑ m ∈ Ioc A B, a (m + x)) - ∑ m ∈ Ioc A B, a m‖ ≤ 2 * x := by
  have hshift : (∑ m ∈ Ioc A B, a (m + x)) =
      ∑ m ∈ Ioc (A + x) (B + x), a m := by
    rw [← map_add_right_Ioc A B x, sum_map]
    rfl
  have hi (p q : ℕ) (hpq : p ≤ q) :
      (∑ m ∈ Ioc p q, a m) = (∑ m ∈ Ioc 0 q, a m) - ∑ m ∈ Ioc 0 p, a m := by
    exact eq_sub_of_add_eq' (sum_Ioc_consecutive a (Nat.zero_le p) hpq)
  have heq : (∑ m ∈ Ioc (A + x) (B + x), a m) - ∑ m ∈ Ioc A B, a m =
      (∑ m ∈ Ioc B (B + x), a m) - ∑ m ∈ Ioc A (A + x), a m := by
    rw [hi (A+x) (B+x) (Nat.add_le_add_right hAB x), hi A B hAB,
      hi B (B+x) (Nat.le_add_right _ _), hi A (A+x) (Nat.le_add_right _ _)]
    abel
  have htail (q : ℕ) : ‖∑ m ∈ Ioc q (q+x), a m‖ ≤ (x : ℝ) := by
    calc
      _ ≤ ∑ m ∈ Ioc q (q+x), ‖a m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Ioc q (q+x), (1 : ℝ) := sum_le_sum (fun m _ => ha m)
      _ = x := by simp
  rw [hshift, heq]
  exact (norm_sub_le _ _).trans (by linarith [htail A, htail B])

theorem norm_scaleMean_shift_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) (x : ℕ) :
    ‖LambertDigits.Digits.Laws.scaleMean (fun m => a (m+x)) u - LambertDigits.Digits.Laws.scaleMean a u‖ ≤
      2 * x / u := by
  unfold LambertDigits.Digits.Laws.scaleMean
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  apply div_le_div_of_nonneg_right _ hu.le
  exact norm_sum_Ioc_shift_sub_le a ha _ _ x (Nat.floor_mono (by linarith))

/-- The exact rounding error of cardinality normalization for complex tests. -/
theorem norm_uniformC_sub_scaleMean_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖meanFinC (sample u) a - LambertDigits.Digits.Laws.scaleMean a u‖ ≤ 1 / u := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let S := sample u
  have hcard : 0 < S.card := by
    have h := (abs_lt.mp (sample_card_error hu0.le)).1
    change -1 < (S.card : ℝ) - u at h
    exact_mod_cast (show (0 : ℝ) < S.card by linarith)
  have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hB : ‖meanFinC S a‖ ≤ 1 := norm_mean_fin_c_le S a (by norm_num) (fun n _ => ha n)
  have hsum : (∑ n ∈ S, a n) = (S.card : ℂ) * meanFinC S a := by
    unfold meanFinC
    field_simp
  have heq : meanFinC S a - LambertDigits.Digits.Laws.scaleMean a u =
      (((u - S.card) / u : ℝ) : ℂ) * meanFinC S a := by
    change meanFinC S a - (∑ n ∈ S, a n) / (u : ℂ) = _
    rw [hsum]
    push_cast
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    field_simp [huC]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hu0]
  have hce : |u - (S.card : ℝ)| ≤ 1 := by
    simpa only [abs_sub_comm] using (sample_card_error hu0.le).le
  calc
    _ ≤ (1 / u) * 1 := mul_le_mul
      (div_le_div_of_nonneg_right hce hu0.le) hB (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- A specific d and an arbitrary fixed window start x. -/
theorem norm_sampleShift_sub_scaleMean_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hN : 2 * (Q Y : ℝ) ≤ N Y)
    {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) (x : ℕ) :
    ‖(∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x)) -
      LambertDigits.Digits.Laws.scaleMean a (N Y / d)‖ ≤
      8 * ((Q Y : ℝ) + D Y) / N Y + (1 + 2 * x) / Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hYu : Y ≤ N Y / d := by
    apply (le_div_iff₀ hdR).mpr
    dsimp [N]
    nlinarith [show (d : ℝ) ≤ D Y by exact_mod_cast hdD]
  have hu : 1 ≤ N Y / d := hY.trans hYu
  have hu0 : 0 < N Y / d := hY0.trans_le hYu
  have h1 := norm_positionsC_le hY hN hd hdD (fun m => a (m+x)) (fun m => ha _)
  have h2 := norm_uniformC_sub_scaleMean_le (fun m => a (m+x)) (fun m => ha _) hu
  have h3 := norm_scaleMean_shift_sub_le a ha hu0 x
  have h12 := norm_sub_le_norm_sub_add_norm_sub
    (∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x))
    (meanFinC (sample (N Y / d)) (fun m => a (m+x)))
    (LambertDigits.Digits.Laws.scaleMean (fun m => a (m+x)) (N Y / d))
  have h123 := norm_sub_le_norm_sub_add_norm_sub
    (∑ n ∈ probe Y, (totalWeight Y n : ℂ) * a (coverIndex d n + x))
    (LambertDigits.Digits.Laws.scaleMean (fun m => a (m+x)) (N Y / d))
    (LambertDigits.Digits.Laws.scaleMean a (N Y / d))
  have hbound : 1 / (N Y / d) + 2 * x / (N Y / d) ≤ (1 + 2 * x) / Y := by
    rw [← add_div]
    exact div_le_div_of_nonneg_left (by positivity) hY0 hYu
  linarith

end LambertDigits.Poisson.Hits

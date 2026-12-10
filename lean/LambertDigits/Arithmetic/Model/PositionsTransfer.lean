import LambertDigits.Arithmetic.Model.ArrayParameter
import LambertDigits.Arithmetic.Model.Undilation
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.ParameterRatios

/-! # From the arithmetic cell average to the restricted dilation average

Paper: Proposition B.29(iii), `eq:arith-positions`, and the connection
to Lemma. The cells retain their exact number J_η, independently
of initial classes and deletions. The cardinality normalization of
the position law is explicitly compared with the real scale.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model

theorem abs_finset_mean_sub_mean_le {A : Type} (s : Finset A)
    (hs : s.Nonempty) (f g : A → ℝ) (E : ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ E) :
    |(∑ i ∈ s, f i) / s.card - (∑ i ∈ s, g i) / s.card| ≤ E := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    |∑ i ∈ s, (f i - g i)| ≤ ∑ i ∈ s, |f i - g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, E := sum_le_sum h
    _ = E * s.card := by simp [mul_comm]

theorem abs_finset_mean_sub_le {A : Type} (s : Finset A)
    (hs : s.Nonempty) (f : A → ℝ) (L E : ℝ)
    (h : ∀ i ∈ s, |f i - L| ≤ E) :
    |(∑ i ∈ s, f i) / s.card - L| ≤ E := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  have hm := abs_finset_mean_sub_mean_le s hs f (fun _ => L) E h
  simpa only [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ L hc] using hm

theorem sum_Ioc_shift (a : ℕ → ℝ) (A B x : ℕ) :
    (∑ m ∈ Ioc A B, a (m + x)) = ∑ m ∈ Ioc (A + x) (B + x), a m := by
  rw [← map_add_right_Ioc A B x, sum_map]
  rfl

/-- For nonnegative tests, a shift by x costs at most x. -/
theorem dyadicMean_shift_le (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {u : ℝ} (hu : 0 < u) (x : ℕ) :
    |dyadicMean (fun m => a (m + x)) u - dyadicMean a u| ≤ (x : ℝ) / u := by
  unfold dyadicMean intervalSum
  rw [← sub_div, abs_div, abs_of_pos hu]
  apply div_le_div_of_nonneg_right _ hu.le
  rw [sum_Ioc_shift]
  have hab : ⌊u⌋₊ ≤ ⌊2 * u⌋₊ := Nat.floor_mono (by linarith)
  exact abs_sum_ioc_boundary_le (by omega) (by omega) hab (by omega)
    (by omega) (by omega) a ha0 ha1

/-- The integer position normalization costs at most 1/u. -/
theorem positions_mean_near_dyadic_mean {N : ℝ} {d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |positionsMean N d f - dyadicMean f (N / d)| ≤ 1 / (N / d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : 0 < N / (d : ℝ) := div_pos hN hdR
  have hc := (sample_card_error hu.le).le
  have hm0 := positions_mean_nonneg (N := N) (d := d) hf0
  have hm1 := positions_mean_le_one (N := N) (d := d) hf1
  change |positionsMean N d f -
    (∑ m ∈ sample (N / d), f m) / (N / d)| ≤ 1 / (N / d)
  rw [← card_mul_positions_mean N d f]
  have heq : positionsMean N d f -
      ((sample (N / d)).card : ℝ) * positionsMean N d f / (N / d) =
      ((N / d - ((sample (N / d)).card : ℝ)) * positionsMean N d f) / (N / d) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hu]
  apply div_le_div_of_nonneg_right _ hu.le
  rw [abs_mul, abs_sub_comm, abs_of_nonneg hm0]
  exact (mul_le_mul hc hm1 hm0 (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)

namespace PaperParameter

/-- The word length is negligible relative to the output scale itself. -/
theorem ell_div_Y_tendsto :
    Tendsto (fun Y => (ell Y : ℝ) / Y) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Y : ℝ => Real.log Y ^ 2 / Y) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact div_nonneg (Nat.cast_nonneg _) hY.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 0]
      with Y hY hlam
    have hY0 : 0 < Y := by linarith
    have hlog0 : 0 ≤ Real.log Y := (Real.log_pos hY).le
    have hpow : lambda Y ^ 2 ≤ Real.log Y ^ 2 :=
      (sq_le_sq₀ hlam hlog0).mpr (Real.log_le_self hlog0)
    exact div_le_div_of_nonneg_right ((Nat.floor_le (sq_nonneg (lambda Y))).trans hpow) hY0.le

end PaperParameter

namespace PaperArray
open PaperParameter

/-- The test average over exactly the readable target positions of a word. -/
def wordTest (a : ℕ → ℝ) (Y : ℝ) (m : ℕ) : ℝ :=
  (∑ x ∈ Ioc (x0 Y) (ell Y), a (m + x)) / (ell Y - x0 Y : ℕ)

/-- Actual arithmetic target cells; initial classes are not deleted here. -/
def cellTest (a : ℕ → ℝ) (Y η : ℝ) (n : ℕ) : ℝ :=
  (∑ c ∈ cells (words Y η) (x0 Y) (ell Y),
    a (coverIndex c.1 n + c.2)) / J Y η

/-- The actual two stage sample average of the normalized cell test. -/
def arithCellMean (a : ℕ → ℝ) (Y η : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n * cellTest a Y η n

theorem words_eq_near_dilations (Y η : ℝ) :
    words Y η = nearDilations (D Y) η := rfl

theorem word_test_nonneg (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (Y : ℝ) (m : ℕ) :
    0 ≤ wordTest a Y m :=
  div_nonneg (sum_nonneg fun _ _ => ha0 _) (Nat.cast_nonneg _)

theorem word_test_le_one (a : ℕ → ℝ) (ha1 : ∀ n, a n ≤ 1)
    (Y : ℝ) (hmargin : x0 Y < ell Y) (m : ℕ) : wordTest a Y m ≤ 1 := by
  have hk : (0 : ℝ) < (ell Y - x0 Y : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hmargin
  unfold wordTest
  apply (div_le_iff₀ hk).mpr
  calc
    (∑ x ∈ Ioc (x0 Y) (ell Y), a (m + x)) ≤
        ∑ _x ∈ Ioc (x0 Y) (ell Y), (1 : ℝ) := sum_le_sum (fun _ _ => ha1 _)
    _ = 1 * (ell Y - x0 Y : ℕ) := by simp

theorem cell_test_eq_word_mean (a : ℕ → ℝ) (Y η : ℝ) (n : ℕ) :
    cellTest a Y η n =
      (∑ d ∈ words Y η, wordTest a Y (coverIndex d n)) / M Y η := by
  simp only [cellTest, cells, sum_product, wordTest, J, Nat.cast_mul]
  simp_rw [← sum_div]
  ring

theorem arith_cell_mean_eq_word_mean (a : ℕ → ℝ) (Y η : ℝ) :
    arithCellMean a Y η =
      (∑ d ∈ words Y η, ∑ n ∈ probe Y,
        totalWeight Y n * wordTest a Y (coverIndex d n)) / M Y η := by
  simp only [arithCellMean, cell_test_eq_word_mean, ← mul_div_assoc, mul_sum]
  simp_rw [← sum_div]
  rw [sum_comm]

theorem dyadic_mean_word_test (a : ℕ → ℝ) (Y u : ℝ) :
    dyadicMean (wordTest a Y) u =
      (∑ x ∈ Ioc (x0 Y) (ell Y), dyadicMean (fun m => a (m + x)) u) /
        (ell Y - x0 Y : ℕ) := by
  unfold dyadicMean intervalSum wordTest
  simp_rw [← sum_div]
  rw [sum_comm]
  ring

theorem dyadic_mean_word_test_near (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) (Y : ℝ) (hmargin : x0 Y < ell Y)
    {u : ℝ} (hu : 0 < u) :
    |dyadicMean (wordTest a Y) u - dyadicMean a u| ≤ (ell Y : ℝ) / u := by
  rw [dyadic_mean_word_test]
  have hs : (Ioc (x0 Y) (ell Y)).Nonempty := ⟨ell Y, mem_Ioc.mpr ⟨hmargin, le_rfl⟩⟩
  have h := abs_finset_mean_sub_le (Ioc (x0 Y) (ell Y)) hs
    (fun x => dyadicMean (fun m => a (m + x)) u) (dyadicMean a u) ((ell Y : ℝ) / u) ?_
  · simpa only [Nat.card_Ioc] using h
  · intro x hx
    calc
      |dyadicMean (fun m => a (m + x)) u - dyadicMean a u| ≤ (x : ℝ) / u :=
        dyadicMean_shift_le a ha0 ha1 hu x
      _ ≤ (ell Y : ℝ) / u := div_le_div_of_nonneg_right
        (by exact_mod_cast (mem_Ioc.mp hx).2) hu.le

/-- One word: position error, cardinality normalization and translation. -/
theorem word_mean_near (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y : ℝ} (hY : 0 < Y)
    (hmargin : x0 Y < ell Y) {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) :
    |(∑ n ∈ probe Y, totalWeight Y n * wordTest a Y (coverIndex d n)) -
      dyadicMean a (N Y / d)| ≤
        4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : (d : ℝ) ≤ D Y := by exact_mod_cast hdD
  have hu : 0 < N Y / (d : ℝ) := div_pos (N_pos hY) hdR
  have hYu : Y ≤ N Y / (d : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    change Y * d ≤ (D Y : ℝ) * Y
    nlinarith
  have hw0 := word_test_nonneg a ha0 Y
  have hw1 := word_test_le_one a ha1 Y hmargin
  have hp := total_weight_positions_bound Y hY hd hdD (wordTest a Y) hw0 hw1
  have hn := positions_mean_near_dyadic_mean (N_pos hY) hd (wordTest a Y) hw0 hw1
  have hs := dyadic_mean_word_test_near a ha0 ha1 Y hmargin hu
  have htr1 := abs_sub_le
    (∑ n ∈ probe Y, totalWeight Y n * wordTest a Y (coverIndex d n))
    (positionsMean (N Y) d (wordTest a Y)) (dyadicMean (wordTest a Y) (N Y / d))
  have htr2 := abs_sub_le
    (∑ n ∈ probe Y, totalWeight Y n * wordTest a Y (coverIndex d n))
    (dyadicMean (wordTest a Y) (N Y / d)) (dyadicMean a (N Y / d))
  have hell1 : (1 : ℝ) ≤ ell Y := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hmargin))
  have hround : 1 / (N Y / d) + (ell Y : ℝ) / (N Y / d) ≤ 2 * (ell Y : ℝ) / Y := by
    calc
      1 / (N Y / d) + (ell Y : ℝ) / (N Y / d) = (1 + (ell Y : ℝ)) / (N Y / d) := by ring
      _ ≤ (1 + (ell Y : ℝ)) / Y :=
        div_le_div_of_nonneg_left (by positivity) hY hYu
      _ ≤ 2 * (ell Y : ℝ) / Y := div_le_div_of_nonneg_right (by linarith) hY.le
  linarith

/-- The complete position transfer with the average restricted in advance. -/
theorem arith_cell_mean_near (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y η : ℝ} (hY : 0 < Y)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hmargin : x0 Y < ell Y) :
    |arithCellMean a Y η - nearMean a (D Y) η Y| ≤
      4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y := by
  rw [arith_cell_mean_eq_word_mean]
  have hs : (words Y η).Nonempty := dilations_nonempty (D_pos Y) hη0 hη1
  have h := abs_finset_mean_sub_mean_le (words Y η) hs
    (fun d => ∑ n ∈ probe Y, totalWeight Y n * wordTest a Y (coverIndex d n))
    (fun d => dyadicMean a (N Y / d))
    (4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y) ?_
  · simpa only [M, nearMean, words_eq_near_dilations, N] using h
  · intro d hd
    exact word_mean_near a ha0 ha1 hY hmargin (dilations_pos hd) (dilations_le hd)

/-- The error depends on neither the test nor η. -/
def positionsTransferError (Y : ℝ) : ℝ :=
  4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y

theorem positions_transfer_error_tendsto :
    Tendsto positionsTransferError atTop (𝓝 0) := by
  change Tendsto (fun Y =>
    4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y) atTop (𝓝 0)
  have h := position_error_tendsto.add (ell_div_Y_tendsto.const_mul 2)
  simpa only [add_zero, mul_zero, mul_div_assoc] using h

/-- An explicit threshold, uniform over all tests 0≤a≤1 and all nearby dilations. -/
theorem arith_cell_mean_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) →
      |arithCellMean a Y η - nearMean a (D Y) η Y| ≤ ε := by
  apply eventually_atTop.mp
  filter_upwards [positions_transfer_error_tendsto.eventually (ge_mem_nhds hε),
    eventually_gt_atTop (0 : ℝ), eventually_x0_lt_ell] with Y hεY hY hmargin
  intro η hη0 hη1 a ha0 ha1
  exact (arith_cell_mean_near a ha0 ha1 hY hη0 hη1 hmargin).trans hεY

/-- The one sided removal of dilation follows only after the arithmetic cell transfer. -/
theorem arith_cell_mean_le_dyadic_mean (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y η : ℝ} (hY : 0 < Y)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hmargin : x0 Y < ell Y) :
    arithCellMean a Y η ≤ dyadicMean a Y + 4 * η + 3 / Y + positionsTransferError Y := by
  have hpos := (abs_le.mp (arith_cell_mean_near a ha0 ha1 hY hη0 hη1 hmargin)).2
  have habs : ∀ n, |a n| ≤ 1 := fun n => by rw [abs_of_nonneg (ha0 n)]; exact ha1 n
  have hnear := near_mean_le a habs (D_pos Y) hη0 hY
  unfold positionsTransferError
  linarith

#print axioms arith_cell_mean_near
#print axioms arith_cell_mean_threshold
#print axioms arith_cell_mean_le_dyadic_mean

end PaperArray
end LambertDigits.Arithmetic.Model

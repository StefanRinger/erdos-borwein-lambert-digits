import LambertDigits.Additive.Model.TameParameters
import LambertDigits.Arithmetic.Model.PositionsTransfer

/-!
# Position and dilation-removal adapters for the C-dependent boundary

Only the readable target range x0(C,Y)<x<=ell(Y) is adjusted. The actual
two-stage sample, nearby words, and existing position error remain
unchanged. For fixed C, the threshold is uniform over all tests between
zero and one and all 0<eta<=1.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The test average over exactly the readable target positions of a word. -/
def wordTest (a : ℕ → ℝ) (C : ℕ) (Y : ℝ) (m : ℕ) : ℝ :=
  (∑ x ∈ Ioc (TameParameters.x0 C Y) (ell Y), a (m + x)) / (ell Y - TameParameters.x0 C Y : ℕ)

/-- Actual arithmetic target cells; initial classes are not deleted here. -/
def cellTest (a : ℕ → ℝ) (C : ℕ) (Y η : ℝ) (n : ℕ) : ℝ :=
  (∑ c ∈ cells (words Y η) (TameParameters.x0 C Y) (ell Y),
    a (coverIndex c.1 n + c.2)) / TameParameters.J C Y η

/-- The actual two stage sample average of the normalized cell test. -/
def arithCellMean (a : ℕ → ℝ) (C : ℕ) (Y η : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n * cellTest a C Y η n

theorem word_test_nonneg (a : ℕ → ℝ) (C : ℕ) (ha0 : ∀ n, 0 ≤ a n) (Y : ℝ) (m : ℕ) :
    0 ≤ wordTest a C Y m :=
  div_nonneg (sum_nonneg fun _ _ => ha0 _) (Nat.cast_nonneg _)

theorem word_test_le_one (a : ℕ → ℝ) (C : ℕ) (ha1 : ∀ n, a n ≤ 1)
    (Y : ℝ) (hmargin : TameParameters.x0 C Y < ell Y) (m : ℕ) : wordTest a C Y m ≤ 1 := by
  have hk : (0 : ℝ) < (ell Y - TameParameters.x0 C Y : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hmargin
  unfold wordTest
  apply (div_le_iff₀ hk).mpr
  calc
    (∑ x ∈ Ioc (TameParameters.x0 C Y) (ell Y), a (m + x)) ≤
        ∑ _x ∈ Ioc (TameParameters.x0 C Y) (ell Y), (1 : ℝ) := sum_le_sum (fun _ _ => ha1 _)
    _ = 1 * (ell Y - TameParameters.x0 C Y : ℕ) := by simp

theorem cell_test_eq_word_mean (a : ℕ → ℝ) (C : ℕ) (Y η : ℝ) (n : ℕ) :
    cellTest a C Y η n =
      (∑ d ∈ words Y η, wordTest a C Y (coverIndex d n)) / M Y η := by
  simp only [cellTest, cells, sum_product, wordTest, TameParameters.J, Nat.cast_mul]
  simp_rw [← sum_div]
  ring

theorem arith_cell_mean_eq_word_mean (a : ℕ → ℝ) (C : ℕ) (Y η : ℝ) :
    arithCellMean a C Y η =
      (∑ d ∈ words Y η, ∑ n ∈ probe Y,
        totalWeight Y n * wordTest a C Y (coverIndex d n)) / M Y η := by
  simp only [arithCellMean, cell_test_eq_word_mean, ← mul_div_assoc, mul_sum]
  simp_rw [← sum_div]
  rw [sum_comm]

theorem dyadic_mean_word_test (a : ℕ → ℝ) (C : ℕ) (Y u : ℝ) :
    dyadicMean (wordTest a C Y) u =
      (∑ x ∈ Ioc (TameParameters.x0 C Y) (ell Y), dyadicMean (fun m => a (m + x)) u) /
        (ell Y - TameParameters.x0 C Y : ℕ) := by
  unfold dyadicMean intervalSum wordTest
  simp_rw [← sum_div]
  rw [sum_comm]
  ring

theorem dyadic_mean_word_test_near (a : ℕ → ℝ) (C : ℕ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) (Y : ℝ) (hmargin : TameParameters.x0 C Y < ell Y)
    {u : ℝ} (hu : 0 < u) :
    |dyadicMean (wordTest a C Y) u - dyadicMean a u| ≤ (ell Y : ℝ) / u := by
  rw [dyadic_mean_word_test]
  have hs : (Ioc (TameParameters.x0 C Y) (ell Y)).Nonempty := ⟨ell Y, mem_Ioc.mpr ⟨hmargin, le_rfl⟩⟩
  have h := abs_finset_mean_sub_le (Ioc (TameParameters.x0 C Y) (ell Y)) hs
    (fun x => dyadicMean (fun m => a (m + x)) u) (dyadicMean a u) ((ell Y : ℝ) / u) ?_
  · simpa only [Nat.card_Ioc] using h
  · intro x hx
    calc
      |dyadicMean (fun m => a (m + x)) u - dyadicMean a u| ≤ (x : ℝ) / u :=
        dyadicMean_shift_le a ha0 ha1 hu x
      _ ≤ (ell Y : ℝ) / u := div_le_div_of_nonneg_right
        (by exact_mod_cast (mem_Ioc.mp hx).2) hu.le

/-- One word: position error, cardinality normalization and translation. -/
theorem word_mean_near (a : ℕ → ℝ) (C : ℕ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y : ℝ} (hY : 0 < Y)
    (hmargin : TameParameters.x0 C Y < ell Y) {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y) :
    |(∑ n ∈ probe Y, totalWeight Y n * wordTest a C Y (coverIndex d n)) -
      dyadicMean a (N Y / d)| ≤
        4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : (d : ℝ) ≤ D Y := by exact_mod_cast hdD
  have hu : 0 < N Y / (d : ℝ) := div_pos (N_pos hY) hdR
  have hYu : Y ≤ N Y / (d : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    change Y * d ≤ (D Y : ℝ) * Y
    nlinarith
  have hw0 := word_test_nonneg a C ha0 Y
  have hw1 := word_test_le_one a C ha1 Y hmargin
  have hp := total_weight_positions_bound Y hY hd hdD (wordTest a C Y) hw0 hw1
  have hn := positions_mean_near_dyadic_mean (N_pos hY) hd (wordTest a C Y) hw0 hw1
  have hs := dyadic_mean_word_test_near a C ha0 ha1 Y hmargin hu
  have htr1 := abs_sub_le
    (∑ n ∈ probe Y, totalWeight Y n * wordTest a C Y (coverIndex d n))
    (positionsMean (N Y) d (wordTest a C Y)) (dyadicMean (wordTest a C Y) (N Y / d))
  have htr2 := abs_sub_le
    (∑ n ∈ probe Y, totalWeight Y n * wordTest a C Y (coverIndex d n))
    (dyadicMean (wordTest a C Y) (N Y / d)) (dyadicMean a (N Y / d))
  have hell1 : (1 : ℝ) ≤ ell Y := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hmargin))
  have hround : 1 / (N Y / d) + (ell Y : ℝ) / (N Y / d) ≤ 2 * (ell Y : ℝ) / Y := by
    calc
      1 / (N Y / d) + (ell Y : ℝ) / (N Y / d) = (1 + (ell Y : ℝ)) / (N Y / d) := by ring
      _ ≤ (1 + (ell Y : ℝ)) / Y :=
        div_le_div_of_nonneg_left (by positivity) hY hYu
      _ ≤ 2 * (ell Y : ℝ) / Y := div_le_div_of_nonneg_right (by linarith) hY.le
  linarith

/-- The complete position transfer with the average restricted in advance. -/
theorem arith_cell_mean_near (a : ℕ → ℝ) (C : ℕ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y η : ℝ} (hY : 0 < Y)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hmargin : TameParameters.x0 C Y < ell Y) :
    |arithCellMean a C Y η - nearMean a (D Y) η Y| ≤
      4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y := by
  rw [arith_cell_mean_eq_word_mean]
  have hs : (words Y η).Nonempty := dilations_nonempty (D_pos Y) hη0 hη1
  have h := abs_finset_mean_sub_mean_le (words Y η) hs
    (fun d => ∑ n ∈ probe Y, totalWeight Y n * wordTest a C Y (coverIndex d n))
    (fun d => dyadicMean a (N Y / d))
    (4 * ((Q Y : ℝ) + D Y) / N Y + 2 * (ell Y : ℝ) / Y) ?_
  · simpa only [M, nearMean, words_eq_near_dilations, N] using h
  · intro d hd
    exact word_mean_near a C ha0 ha1 hY hmargin (dilations_pos hd) (dilations_le hd)

/-- An explicit threshold, uniform over all tests 0≤a≤1 and all nearby dilations. -/
theorem arith_cell_mean_threshold (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) →
      |arithCellMean a C Y η - nearMean a (D Y) η Y| ≤ ε := by
  apply eventually_atTop.mp
  filter_upwards [positions_transfer_error_tendsto.eventually (ge_mem_nhds hε),
    eventually_gt_atTop (0 : ℝ), TameParameters.eventually_x0_lt_ell C] with Y hεY hY hmargin
  intro η hη0 hη1 a ha0 ha1
  exact (arith_cell_mean_near a C ha0 ha1 hY hη0 hη1 hmargin).trans hεY

/-- The one sided removal of dilation follows only after the arithmetic cell transfer. -/
theorem arith_cell_mean_le_dyadic_mean (a : ℕ → ℝ) (C : ℕ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {Y η : ℝ} (hY : 0 < Y)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hmargin : TameParameters.x0 C Y < ell Y) :
    arithCellMean a C Y η ≤ dyadicMean a Y + 4 * η + 3 / Y + positionsTransferError Y := by
  have hpos := (abs_le.mp (arith_cell_mean_near a C ha0 ha1 hY hη0 hη1 hmargin)).2
  have habs : ∀ n, |a n| ≤ 1 := fun n => by rw [abs_of_nonneg (ha0 n)]; exact ha1 n
  have hnear := near_mean_le a habs (D_pos Y) hη0 hY
  unfold positionsTransferError
  linarith

#print axioms arith_cell_mean_near
#print axioms arith_cell_mean_threshold
#print axioms arith_cell_mean_le_dyadic_mean

end LambertDigits.Additive.Model.TameModel

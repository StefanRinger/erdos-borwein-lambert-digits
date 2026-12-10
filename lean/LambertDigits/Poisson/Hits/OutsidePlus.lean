import LambertDigits.Poisson.Hits.OutsideMinus

/-! # External plus sources on the full half-interval of all dilations -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem plus_word_outside_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) {d : ℕ} (hd : d ∈ words Y (1 / 2)) :
    (∑ n ∈ probe Y, totalWeight Y n *
      outsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      minusOutsideErrorFull Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hN0 := N_pos hY0
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hw0 : ∀ n ∈ probe Y, 0 ≤ totalWeight Y n := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  have hw1 : ∀ n ∈ probe Y, totalWeight Y n ≤ 2 / N Y := by
    intro n _
    rw [total_weight_eq_point_mass]
    exact point_mass_le_two_div (Q_pos Y) hN
  have hfin := weighted_outside_cell_test_le (probe Y) (dilations_pos hd)
    hmargin (show ell Y ≤ LPrime Y by unfold LPrime; omega)
    (fun n hn => by
      apply (Nat.le_floor_iff (by positivity : 0 ≤ 12 * Y)).mpr
      have h := cover_index_le_five_y hY hd hn
      linarith) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le ⌊12 * Y⌋₊ (x0 Y)
    (by norm_num : (1 : ℝ) < 3/2) (by norm_num : (3/2 : ℝ) < 2)
  norm_num only [show (3/2 : ℝ)-1=1/2 by norm_num] at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      _ ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = _ := by unfold N; field_simp
  have hUfactor : (2 / Y) * (⌊12 * Y⌋₊ : ℝ) ≤ 24 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 12 * Y))
      (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (12 * Y) = 24 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources ⌊12 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (outsideSources ⌊12 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) * (⌊12 * Y⌋₊ : ℝ) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊12 * Y⌋₊ : ℝ)) * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) := by ring
    _ ≤ 24 * ((3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by unfold minusOutsideErrorFull; ring

theorem plus_outside_mean_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) :
    PaperArray.outsideMean Y (1 / 2) ≤ minusOutsideErrorFull Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold PaperArray.outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y (1 / 2), minusOutsideErrorFull Y :=
      sum_le_sum (fun d hd => plus_word_outside_full_le hY hN hmargin hell hd)
    _ = minusOutsideErrorFull Y * (M Y (1 / 2) : ℝ) := by simp [M, mul_comm]

theorem plus_outside_mean_full_tendsto :
    Tendsto (fun Y => PaperArray.outsideMean Y (1 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ minus_outside_error_full_tendsto
  · exact Eventually.of_forall (fun Y => by
      unfold PaperArray.outsideMean outsideCellTest
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro d hd
      apply sum_nonneg
      intro n hn
      apply mul_nonneg
      · rw [total_weight_eq_point_mass]
        exact point_mass_nonneg _ _ _
      · apply div_nonneg _ (Nat.cast_nonneg _)
        exact sum_nonneg (fun x hx => by split_ifs <;> norm_num))
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
      eventually_x0_lt_ell, eventually_ell_le_Y] with Y hY hN hm he
    exact plus_outside_mean_full_le hY hN hm he

#print axioms plus_word_outside_full_le
#print axioms plus_outside_mean_full_tendsto
end LambertDigits.Poisson.Hits

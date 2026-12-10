import LambertDigits.Arithmetic.Model.MinusOutsideSources

/-!
# External minus sources over the full half-word family

The void estimate uses η≤1/4. The hit count law explicitly
requires η=1/2. The larger uniform source bound 12Y completes this
additional purely deterministic boundary calculation.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem cover_index_le_five_y {Y : ℝ} (hY : 1 ≤ Y)
    {d n : ℕ} (hd : d ∈ words Y (1 / 2)) (hn : n ∈ probe Y) :
    (coverIndex d n : ℝ) ≤ 5 * Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hdR : (0 : ℝ) < d := by exact_mod_cast dilations_pos hd
  have hnear := dilations_restricted hd
  have htwo : (D Y : ℝ) ≤ 2 * d := by norm_num at hnear; linarith
  have hn2 : (n : ℝ) ≤ 2 * N Y :=
    (by exact_mod_cast (mem_Ioc.mp hn).2 : (n : ℝ) ≤ ⌊2 * N Y⌋₊).trans
      (Nat.floor_le (mul_nonneg (by norm_num) (N_pos hY0).le))
  have hratio : (n : ℝ) / d ≤ 4 * Y := by
    apply (div_le_iff₀ hdR).mpr
    dsimp [N] at hn2
    nlinarith [mul_le_mul_of_nonneg_right htwo hY0.le]
  have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
  change (coverIndex d n : ℝ) < (n : ℝ) / d + 1 at hceil
  linarith

theorem minus_outside_index_le_twelve_y {Y : ℝ} (hY : 1 ≤ Y)
    (hell : (ell Y : ℝ) ≤ Y) {d n : ℕ}
    (hd : d ∈ words Y (1 / 2)) (hn : n ∈ probe Y) :
    2 * (coverIndex d n + ell Y) ≤ ⌊12 * Y⌋₊ := by
  have hm := cover_index_le_five_y hY hd hn
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 12 * Y)).mpr
  push_cast
  linarith

def minusOutsideErrorFull (Y : ℝ) : ℝ :=
  24 * (3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))

theorem minus_word_outside_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) {d : ℕ} (hd : d ∈ words Y (1 / 2)) :
    (∑ n ∈ probe Y, totalWeight Y n *
      minusOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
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
  have hfin := weighted_minus_outside_cell_test_le (probe Y) (dilations_pos hd)
    hmargin (le_rfl : ell Y + x0 Y ≤ LPrime Y)
    (fun n hn => minus_outside_index_le_twelve_y hY hell hd hn) (totalWeight Y)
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

theorem primeReciprocal_twelveY_upper :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop, primeReciprocal (12 * Y) ≤ lambda Y + C := by
  obtain ⟨B, hB⟩ := mertens_threshold
  obtain ⟨X₀, _hX₀, hX⟩ := hB 1 (by norm_num)
  refine ⟨B + Real.log 2 + 1, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (12 : ℝ)] with Y hYX hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hM := (abs_le.mp (hX (12 * Y) (by linarith))).2
  have hlog : Real.log 12 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogup : Real.log (12 * Y) ≤ 2 * Real.log Y := by
    rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hll : Real.log (Real.log (12 * Y)) ≤ lambda Y + Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < 12 * Y)) hlogup
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY1).ne'] at h
    simpa only [lambda, add_comm] using h
  linarith

theorem minus_outside_error_full_nonneg (Y : ℝ) : 0 ≤ minusOutsideErrorFull Y := by
  unfold minusOutsideErrorFull
  positivity

theorem minus_outside_error_full_tendsto : Tendsto minusOutsideErrorFull atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := primeReciprocal_twelveY_upper
  let A : ℝ := C / 2 + momentError (3 / 2)
  have h4 : Tendsto (fun Y => 4 * lambda Y) atTop atTop :=
    lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hbound : Tendsto (fun Y => (24 * Real.exp A) * Real.exp (-(4 * lambda Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul (24 * Real.exp A)
  apply squeeze_zero' (Eventually.of_forall minus_outside_error_full_nonneg) ?_ hbound
  filter_upwards [hC, lambda_tendsto.eventually_ge_atTop 0] with Y hCY hlam
  have hx : 16 * lambda Y ≤ (x0 Y : ℝ) := by
    simpa only [x0, LambertDigits.Arithmetic.Model.PaperParameter.K, Nat.cast_ofNat] using Nat.le_ceil (16 * lambda Y)
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hx hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 16 * lambda Y by positivity)
  have hexp : Real.log (3 / 2) * (-(x0 Y : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2) ≤ A - 4 * lambda Y := by
    dsimp [A]
    nlinarith
  calc
    minusOutsideErrorFull Y = 24 * Real.exp (Real.log (3 / 2) * (-(x0 Y : ℝ)) +
        (1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2)) := by
      unfold minusOutsideErrorFull
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 24 * Real.exp (A - 4 * lambda Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (24 * Real.exp A) * Real.exp (-(4 * lambda Y)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem minus_outside_mean_full_le {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) :
    MinusArray.outsideMean Y (1 / 2) ≤ minusOutsideErrorFull Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold MinusArray.outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y (1 / 2), minusOutsideErrorFull Y :=
      sum_le_sum (fun d hd => minus_word_outside_full_le hY hN hmargin hell hd)
    _ = minusOutsideErrorFull Y * (M Y (1 / 2) : ℝ) := by simp [M, mul_comm]

theorem eventually_ell_le_Y : ∀ᶠ Y : ℝ in atTop, (ell Y : ℝ) ≤ Y := by
  filter_upwards [ell_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with Y hratio hY
  exact (div_le_iff₀ hY).mp hratio |>.trans_eq (one_mul Y)

theorem minus_outside_mean_full_tendsto :
    Tendsto (fun Y => MinusArray.outsideMean Y (1 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ minus_outside_error_full_tendsto
  · exact Eventually.of_forall (fun Y => by
      unfold MinusArray.outsideMean minusOutsideCellTest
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
    exact minus_outside_mean_full_le hY hN hm he

#print axioms minus_word_outside_full_le
#print axioms minus_outside_error_full_tendsto
#print axioms minus_outside_mean_full_tendsto
end LambertDigits.Poisson.Hits

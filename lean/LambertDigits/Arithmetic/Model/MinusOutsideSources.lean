import LambertDigits.Arithmetic.Model.OutsideSources
import LambertDigits.Arithmetic.Model.MinusElementary

/-!
# Right external sources for n−ω(n)

The unchanged atom and moment bounds are applied to the finite source
set up to floor(8Y). The bound q≤2hMinus(q) supplies this cutoff without
an additional arithmetic assumption.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def minusOutsideHits (m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hMinus q = m + x

def minusOutsideCellTest (m L x0 ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x0 ell, if minusOutsideHits m L x then (1 : ℝ) else 0) /
    (ell - x0 : ℕ)

theorem minus_outside_right {q m L x : ℕ} (hx : 0 < x)
    (hnot : q ∉ Ioc m (m + L)) (hland : hMinus q = m + x) :
    m + L < q := by
  have hheight : hMinus q ≤ q := Nat.sub_le _ _
  rw [hland] at hheight
  by_contra hright
  apply hnot
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem minus_outside_omega {q m L x0 ell x : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hnot : q ∉ Ioc m (m + L))
    (hland : hMinus q = m + x) : x0 < omega q := by
  have hx0 := (mem_Ioc.mp hx).1
  have hxell := (mem_Ioc.mp hx).2
  have hright := minus_outside_right (by omega : 0 < x) hnot hland
  unfold hMinus at hland
  omega

theorem minus_outside_hits_source {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hm : 2 * (m + ell) ≤ U)
    (h : minusOutsideHits m L x) :
    ∃ q ∈ outsideSources U x0, hMinus q = m + x := by
  obtain ⟨q, hq, hnot, hland⟩ := h
  have hsource := source_le_twice_heightMinus hland
  have hqU : q ≤ U := hsource.trans ((Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (mem_Ioc.mp hx).2 m)).trans hm)
  exact ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hqU⟩,
    minus_outside_omega hx hL hnot hland⟩, hland⟩

theorem minus_outside_hits_indicator_le {m L x0 ell x U : ℕ} (hx : x ∈ Ioc x0 ell)
    (hL : ell + x0 ≤ L) (hm : 2 * (m + ell) ≤ U) :
    (if minusOutsideHits m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ outsideSources U x0, if hMinus q = m + x then (1 : ℝ) else 0 := by
  by_cases h : minusOutsideHits m L x
  · rw [if_pos h]
    obtain ⟨q, hq, hland⟩ := minus_outside_hits_source hx hL hm h
    have hs := single_le_sum
      (f := fun q => if hMinus q = m + x then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- One target cell: the atom bound times the number of possible sources with large ω. -/
theorem weighted_minus_outside_hits_le (T : Finset ℕ) {d L x0 ell x U : ℕ}
    (hd : 0 < d) (hx : x ∈ Ioc x0 ell) (hL : ell + x0 ≤ L)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if minusOutsideHits (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ) * α * (outsideSources U x0).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n *
        ∑ q ∈ outsideSources U x0, if hMinus q = coverIndex d n + x then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (minus_outside_hits_indicator_le hx hL (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ outsideSources U x0, ∑ n ∈ T,
        weight n * if hMinus q = coverIndex d n + x then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ outsideSources U x0, (d : ℝ) * α :=
      sum_le_sum fun q _ => weighted_landing_le_atom T hd (hMinus q) x weight hα hw0 hw1
    _ = (d : ℝ) * α * (outsideSources U x0).card := by simp [mul_comm]

/-- The exact cell normalization cancels the factor ell−x₀ again. -/
theorem weighted_minus_outside_cell_test_le (T : Finset ℕ) {d L x0 ell U : ℕ}
    (hd : 0 < d) (hmargin : x0 < ell) (hL : ell + x0 ≤ L)
    (hm : ∀ n ∈ T, 2 * (coverIndex d n + ell) ≤ U) (weight : ℕ → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * minusOutsideCellTest (coverIndex d n) L x0 ell) ≤
      (d : ℝ) * α * (outsideSources U x0).card := by
  have hk : (0 : ℝ) < (ell - x0 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * minusOutsideCellTest (coverIndex d n) L x0 ell) =
      (∑ x ∈ Ioc x0 ell, ∑ n ∈ T,
        weight n * if minusOutsideHits (coverIndex d n) L x then (1 : ℝ) else 0) /
          (ell - x0 : ℕ) := by
    unfold minusOutsideCellTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc x0 ell, (d : ℝ) * α * (outsideSources U x0).card :=
      sum_le_sum fun x hx => weighted_minus_outside_hits_le T hd hx hL hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

namespace MinusArray
open PaperParameter PaperArray

/-- Every possible external minus source lies below the common bound 8Y. -/
theorem outside_index_le_eight_y {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hell : (ell Y : ℝ) ≤ Y) {d n : ℕ}
    (hd : d ∈ words Y η) (hn : n ∈ probe Y) :
    2 * (coverIndex d n + ell Y) ≤ ⌊8 * Y⌋₊ := by
  have hm := PaperArray.cover_index_le_three_y hY hη hd hn
  have hmr : (coverIndex d n : ℝ) ≤ 3 * Y :=
    (by exact_mod_cast hm : (coverIndex d n : ℝ) ≤ (⌊3 * Y⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 8 * Y)).mpr
  push_cast
  linarith

/-- Expected proportion of cells touched by external sources, averaged over
    the words that have already been restricted. -/
def outsideMean (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y,
    totalWeight Y n * minusOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) /
      M Y η

def outsideError (Y : ℝ) : ℝ :=
  16 * (3 / 2 : ℝ) ^ (-(x0 Y : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (8 * Y) + momentError (3 / 2))

theorem word_outside_mean_le {Y η : ℝ} (hY : 3 ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y)
    {d : ℕ} (hd : d ∈ words Y η) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ probe Y, totalWeight Y n *
      minusOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      16 * z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z) := by
  have hY0 : 0 < Y := by linarith
  have hN0 := N_pos hY0
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hz0 : 0 < z := by linarith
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
    (fun n hn => outside_index_le_eight_y hY hη hell hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le ⌊8 * Y⌋₊ (x0 Y) hz1 hz2
  change ((outsideSources ⌊8 * Y⌋₊ (x0 Y)).card : ℝ) ≤
    z ^ (-(x0 Y : ℝ)) * (⌊8 * Y⌋₊ : ℝ) *
      Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z) at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      (d : ℝ) * (2 / N Y) ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = 2 / Y := by unfold N; field_simp
  have hU : (⌊8 * Y⌋₊ : ℝ) ≤ 8 * Y := Nat.floor_le (by positivity)
  have hUfactor : (2 / Y) * (⌊8 * Y⌋₊ : ℝ) ≤ 16 := by
    have h := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (8 * Y) = 16 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources ⌊8 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (outsideSources ⌊8 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * (z ^ (-(x0 Y : ℝ)) * (⌊8 * Y⌋₊ : ℝ) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊8 * Y⌋₊ : ℝ)) * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) := by ring
    _ ≤ 16 * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (8 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by ring

theorem outside_mean_le {Y η : ℝ} (hY : 3 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) :
    outsideMean Y η ≤ outsideError Y := by
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith)
  unfold outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y η, outsideError Y := by
      apply sum_le_sum
      intro d hd
      have h := word_outside_mean_le hY hη1 hN hmargin hell hd
        (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
      norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
      exact h
    _ = outsideError Y * (M Y η : ℝ) := by simp [M, mul_comm]

theorem primeReciprocal_eightY_upper :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop, primeReciprocal (8 * Y) ≤ lambda Y + C := by
  obtain ⟨B, hB⟩ := mertens_threshold
  obtain ⟨X₀, _hX₀, hX⟩ := hB 1 (by norm_num)
  refine ⟨B + Real.log 2 + 1, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (8 : ℝ)] with Y hYX hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hM := (abs_le.mp (hX (8 * Y) (by linarith))).2
  have hlog3 : Real.log 8 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogup : Real.log (8 * Y) ≤ 2 * Real.log Y := by
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hY0.ne']
    linarith
  have hll : Real.log (Real.log (8 * Y)) ≤ lambda Y + Real.log 2 := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < 8 * Y)) hlogup
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hY1).ne'] at h
    simpa only [lambda, add_comm] using h
  linarith

theorem outside_error_nonneg (Y : ℝ) : 0 ≤ outsideError Y := by
  unfold outsideError
  positivity

/-- The remainder cost of external sources vanishes without any arithmetic import. -/
theorem outside_error_tendsto : Tendsto outsideError atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := primeReciprocal_eightY_upper
  let A : ℝ := C / 2 + momentError (3 / 2)
  have h4 : Tendsto (fun Y => 4 * lambda Y) atTop atTop :=
    lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hbound : Tendsto (fun Y => (16 * Real.exp A) * Real.exp (-(4 * lambda Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul (16 * Real.exp A)
  apply squeeze_zero' (Eventually.of_forall outside_error_nonneg) ?_ hbound
  filter_upwards [hC, lambda_tendsto.eventually_ge_atTop 0] with Y hCY hlam
  have hx : 16 * lambda Y ≤ (x0 Y : ℝ) := by
    simpa only [x0, K, Nat.cast_ofNat] using Nat.le_ceil (16 * lambda Y)
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hx hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 16 * lambda Y by positivity)
  have hexp : Real.log (3 / 2) * (-(x0 Y : ℝ)) +
      (1 / 2 : ℝ) * primeReciprocal (8 * Y) + momentError (3 / 2) ≤ A - 4 * lambda Y := by
    dsimp [A]
    nlinarith
  calc
    outsideError Y = 16 * Real.exp (Real.log (3 / 2) * (-(x0 Y : ℝ)) +
        (1 / 2 : ℝ) * primeReciprocal (8 * Y) + momentError (3 / 2)) := by
      unfold outsideError
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 16 * Real.exp (A - 4 * lambda Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (16 * Real.exp A) * Real.exp (-(4 * lambda Y)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem outside_mean_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      outsideMean Y η ≤ ε := by
  have hell : ∀ᶠ Y : ℝ in atTop, (ell Y : ℝ) ≤ Y := by
    filter_upwards [ell_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop (0 : ℝ)] with Y hratio hY
    exact (div_le_iff₀ hY).mp hratio |>.trans_eq (one_mul Y)
  apply eventually_atTop.mp
  filter_upwards [outside_error_tendsto.eventually (ge_mem_nhds hε),
    eventually_ge_atTop (3 : ℝ), eventually_four_Q_le_N, eventually_x0_lt_ell, hell]
    with Y hεY hY hN hmargin hellY
  intro η hη0 hη1
  exact (outside_mean_le hY hη0 hη1 hN hmargin hellY).trans hεY

#print axioms weighted_minus_outside_cell_test_le
#print axioms outside_mean_threshold

end MinusArray
end LambertDigits.Arithmetic.Model

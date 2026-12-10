import LambertDigits.Certificates.PureExcessOutsideData

/-!
# Exterior physical-cell means vanish on all original scales

The original source sample and D(Y) remain unchanged. The high-omega
majorant at 12Y is reused verbatim after the proved physical landing bound.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectOutside
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Binary LambertDigits.Binary.ProxyOutsideSources

def directOutsideMean (r t : ℕ) (Y η : ℝ) : ℝ :=
  (∑ d ∈ words Y η, ∑ n ∈ probe Y, totalWeight Y n *
    physicalOutsideCellTest r t (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η

theorem outsideMean_nonneg (r t : ℕ) (Y η : ℝ) : 0 ≤ directOutsideMean r t Y η := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro n hn
  apply mul_nonneg
  · rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  · apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem div_physical_length_le {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r)
    (x₀ ell : ℕ) : x/(r*ell-r*x₀ : ℕ) ≤ x/(ell-x₀ : ℕ) := by
  rw [← Nat.mul_sub_left_distrib,Nat.cast_mul,← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_self hx
  exact_mod_cast (show 1 ≤ r by omega)

theorem outsideCellTest_boundary_old_le {r : ℕ} (hr : 0 < r) (t m L W x₀ ell : ℕ) :
    physicalOutsideCellTest r t m L x₀ ell ≤
      ((W-L : ℕ) : ℝ)/(ell-x₀ : ℕ)+physicalOutsideCellTest r t m W x₀ ell :=
  (outsideCellTest_boundary_le hr t m L W x₀ ell).trans
    (add_le_add (div_physical_length_le (Nat.cast_nonneg _) hr x₀ ell) le_rfl)

theorem wide_word_mean_full_le {r : ℕ} (hr : 0 < r) (t : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold t : ℝ) ≤ Y)
    {d : ℕ} (hd : d ∈ words Y (1 / 2)) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ probe Y, totalWeight Y n *
      physicalOutsideCellTest r t (coverIndex d n) (wideLength t Y) (x0 Y) (ell Y)) ≤
      24 * z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (12 * Y) + momentError z) := by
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
  have hU : proxySourceThreshold t ≤ ⌊12 * Y⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 12 * Y)).mpr
    linarith
  have hwide : ell Y + t * x0 Y ≤ wideLength t Y := by
    unfold wideLength
    nlinarith
  have hfin := weighted_outside_cellTest_le hr t (probe Y) (dilations_pos hd)
    hmargin hwide hU
    (fun n hn => LambertDigits.Poisson.Hits.minus_outside_index_le_twelve_y hY hell hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le ⌊12 * Y⌋₊ (x0 Y) hz1 hz2
  change ((outsideSources ⌊12 * Y⌋₊ (x0 Y)).card : ℝ) ≤
    z ^ (-(x0 Y : ℝ)) * (⌊12 * Y⌋₊ : ℝ) *
      Real.exp ((z - 1) * primeReciprocal (12 * Y) + momentError z) at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      (d : ℝ) * (2 / N Y) ≤ (D Y : ℝ) * (2 / N Y) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = 2 / Y := by unfold N; field_simp
  have hUfloor : (⌊12 * Y⌋₊ : ℝ) ≤ 12 * Y := Nat.floor_le (by positivity)
  have hUfactor : (2 / Y) * (⌊12 * Y⌋₊ : ℝ) ≤ 24 := by
    have h := mul_le_mul_of_nonneg_left hUfloor (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (12 * Y) = 24 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources ⌊12 * Y⌋₊ (x0 Y)).card := hfin
    _ ≤ (2 / Y) * (outsideSources ⌊12 * Y⌋₊ (x0 Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * (z ^ (-(x0 Y : ℝ)) * (⌊12 * Y⌋₊ : ℝ) *
        Real.exp ((z - 1) * primeReciprocal (12 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊12 * Y⌋₊ : ℝ)) * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (12 * Y) + momentError z)) := by ring
    _ ≤ 24 * (z ^ (-(x0 Y : ℝ)) *
        Real.exp ((z - 1) * primeReciprocal (12 * Y) + momentError z)) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by ring

theorem word_outside_mean_full_le {r : ℕ} (hr : 0 < r) (t : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold t : ℝ) ≤ Y)
    {d : ℕ} (hd : d ∈ words Y (1 / 2)) :
    (∑ n ∈ probe Y, totalWeight Y n *
      physicalOutsideCellTest r t (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) ≤
      boundaryRate t Y + LambertDigits.Poisson.Hits.minusOutsideErrorFull Y := by
  have hw0 (n : ℕ) (hn : n ∈ probe Y) : 0 ≤ totalWeight Y n := by
    rw [total_weight_eq_point_mass]
    exact point_mass_nonneg _ _ _
  have hsum := total_weight_sum Y (show 2 * (Q Y : ℝ) ≤ N Y by nlinarith [Nat.cast_nonneg (α := ℝ) (Q Y)])
  have hfar := wide_word_mean_full_le hr t hY hN hmargin hell hThreshold hd
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hfar
  calc
    _ ≤ ∑ n ∈ probe Y, totalWeight Y n *
        (boundaryRate t Y + physicalOutsideCellTest r t (coverIndex d n) (wideLength t Y) (x0 Y) (ell Y)) := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (hw0 n hn)
      simpa only [wideLength_sub_LPrime, boundaryRate] using
        outsideCellTest_boundary_old_le hr t (coverIndex d n) (LPrime Y) (wideLength t Y) (x0 Y) (ell Y)
    _ = boundaryRate t Y + ∑ n ∈ probe Y, totalWeight Y n *
        physicalOutsideCellTest r t (coverIndex d n) (wideLength t Y) (x0 Y) (ell Y) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
    _ ≤ _ := add_le_add le_rfl hfar

theorem outsideMean_full_le {r : ℕ} (hr : 0 < r) (t : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : x0 Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) (hThreshold : (proxySourceThreshold t : ℝ) ≤ Y) :
    directOutsideMean r t Y (1 / 2) ≤ boundaryRate t Y + LambertDigits.Poisson.Hits.minusOutsideErrorFull Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  unfold directOutsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y (1 / 2), (boundaryRate t Y + LambertDigits.Poisson.Hits.minusOutsideErrorFull Y) :=
      sum_le_sum fun d hd => word_outside_mean_full_le hr t hY hN hmargin hell hThreshold hd
    _ = _ := by simp [M, mul_comm] <;> ring

/-- The actual scaled exterior cost vanishes on the complete half-word family. -/
theorem outsideMean_full_tendsto {r : ℕ} (hr : 0 < r) (t : ℕ) :
    Tendsto (fun Y => directOutsideMean r t Y (1 / 2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun Y => boundaryRate t Y + LambertDigits.Poisson.Hits.minusOutsideErrorFull Y)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (boundaryRate_tendsto t).add LambertDigits.Poisson.Hits.minus_outside_error_full_tendsto
  apply squeeze_zero' (Eventually.of_forall fun Y => outsideMean_nonneg r t Y (1 / 2)) ?_ hh
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
    eventually_x0_lt_ell, LambertDigits.Poisson.Hits.eventually_ell_le_Y,
    eventually_ge_atTop (proxySourceThreshold t : ℝ)] with Y hY hN hm he hT
  exact outsideMean_full_le hr t hY hN hm he hT

#print axioms wide_word_mean_full_le
#print axioms outsideMean_full_tendsto

end LambertDigits.Certificates.PureDirectOutside

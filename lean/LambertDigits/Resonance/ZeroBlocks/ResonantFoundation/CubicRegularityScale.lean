import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PrimeModulusScale

/-!
# The actual regularity exception tends to zero for the explicit CRT scales

The square tail is bounded by 1/T and every small cap has p^E>=2^E.
All losses are explicit and vanish for a window of length O(log log N).
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable section

theorem farTailLogScale_div_nat_tendsto_zero :
    Tendsto (fun N : ℕ => farTailLogScale N / (N : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hconst := hn.inv_tendsto_atTop.const_mul (1 + Real.log 3)
  have hlim := hconst.add hlog
  simp only [mul_zero, zero_add, Function.comp_apply, id_eq] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (farTailLogScale_nonneg N) (Nat.cast_nonneg _))) _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have he := exp_farTailLogScale_le (show 0 < N by omega)
  have hle : farTailLogScale N ≤ 1 + Real.log 3 + Real.log (N : ℝ) := by
    linarith [Real.add_one_le_exp (farTailLogScale N)]
  have hh := div_le_div_of_nonneg_right hle (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  change farTailLogScale N / (N : ℝ) ≤
    (1 + Real.log 3) * (N : ℝ)⁻¹ + Real.log (N : ℝ) / (N : ℝ)
  exact hh.trans_eq (by ring)

theorem linear_window_div_nat_tendsto_zero (J : ℕ → ℕ) {A : ℝ}
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    Tendsto (fun N : ℕ => (J N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hlim := farTailLogScale_div_nat_tendsto_zero.const_mul A
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [hJ] with N hn
  have hh := div_le_div_of_nonneg_right hn (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  simpa only [mul_div_assoc] using hh

theorem linear_window_le_nat_eventually (J : ℕ → ℕ) {A : ℝ}
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    ∀ᶠ N in atTop, J N ≤ N := by
  have hh := (linear_window_div_nat_tendsto_zero J hJ).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh, eventually_ge_atTop 1] with N hn hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjr : (J N : ℝ) < N := (div_lt_one hNr).mp hn
  exact_mod_cast hjr.le

def cubicRegularityError (J : ℕ → ℕ) (N : ℕ) : ℝ :=
  3 * (J N : ℝ) *
    (1 / (cubicSmallCutoff N : ℝ) + (cubicSmallCutoff N : ℝ) / (2 : ℝ) ^ linearSmallCap N)

theorem cubicRegularityError_nonneg (J : ℕ → ℕ) (N : ℕ) :
    0 ≤ cubicRegularityError J N := by unfold cubicRegularityError; positivity

theorem cubicRegularityError_le (J : ℕ → ℕ) {N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hx : 1 ≤ farTailLogScale N) (hJ : (J N : ℝ) ≤ A * farTailLogScale N) :
    cubicRegularityError J N ≤
      3 * A / (farTailLogScale N) ^ 2 +
        6 * A * ((farTailLogScale N) ^ 4 *
          Real.exp (-(Real.log 2) * farTailLogScale N)) := by
  let x := farTailLogScale N
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hTlow : x ^ 3 ≤ (cubicSmallCutoff N : ℝ) := Nat.le_ceil _
  obtain ⟨hTup, hEup, hbase⟩ := cubic_cutoff_scale_bounds hx
  have hTpos : (0 : ℝ) < cubicSmallCutoff N := lt_of_lt_of_le (pow_pos hx0 3) hTlow
  have he : x ≤ (linearSmallCap N : ℝ) := by
    unfold linearSmallCap
    push_cast
    have hh := Nat.le_ceil x
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.exp (Real.log 2 * x) ≤ (2 : ℝ) ^ linearSmallCap N := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hlog.le)
  have hfirst : (J N : ℝ) / cubicSmallCutoff N ≤ A / x ^ 2 := by
    calc
      _ ≤ (A * x) / cubicSmallCutoff N := div_le_div_of_nonneg_right hJ hTpos.le
      _ ≤ (A * x) / x ^ 3 := div_le_div_of_nonneg_left (mul_nonneg hA hx0.le) (pow_pos hx0 3) hTlow
      _ = _ := by field_simp
  have hsecond : (J N : ℝ) * cubicSmallCutoff N / (2 : ℝ) ^ linearSmallCap N ≤
      2 * A * (x ^ 4 * Real.exp (-(Real.log 2) * x)) := by
    calc
      _ ≤ ((A * x) * (2 * x ^ 3)) / (2 : ℝ) ^ linearSmallCap N :=
        div_le_div_of_nonneg_right
          (mul_le_mul hJ hTup (Nat.cast_nonneg _) (mul_nonneg hA hx0.le)) (by positivity)
      _ ≤ ((A * x) * (2 * x ^ 3)) / Real.exp (Real.log 2 * x) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow
      _ = _ := by rw [neg_mul, Real.exp_neg]; ring
  unfold cubicRegularityError
  change 3 * (J N : ℝ) * (1 / (cubicSmallCutoff N : ℝ) +
    (cubicSmallCutoff N : ℝ) / (2 : ℝ) ^ linearSmallCap N) ≤ _
  calc
    _ = 3 * ((J N : ℝ) / cubicSmallCutoff N +
        (J N : ℝ) * cubicSmallCutoff N / (2 : ℝ) ^ linearSmallCap N) := by ring
    _ ≤ 3 * (A / x ^ 2 + 2 * A * (x ^ 4 * Real.exp (-(Real.log 2) * x))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)
    _ = _ := by dsimp [x]; ring

theorem cubicRegularityError_tendsto_zero (J : ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    Tendsto (cubicRegularityError J) atTop (𝓝 0) := by
  have hfirst := (farTailLogScale_tendsto_atTop.inv_tendsto_atTop.pow 2).const_mul (3 * A)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hfirst
  have hp : Tendsto (fun x : ℝ => x ^ (4 : ℕ) * Real.exp (-(Real.log 2) * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((4 : ℕ) : ℝ) (Real.log 2) (Real.log_pos (by norm_num))
  have hsecond := (hp.comp farTailLogScale_tendsto_atTop).const_mul (6 * A)
  simp only [mul_zero, Function.comp_apply] at hsecond
  have hlim := hfirst.add hsecond
  simp only [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => cubicRegularityError_nonneg J N)) _ hlim
  filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1, hJ] with N hx hn
  simpa only [inv_pow, div_eq_mul_inv, Pi.inv_apply] using cubicRegularityError_le J hA hx hn

theorem regularity_exception_cubic_tendsto_zero (J : ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ᶠ N in atTop, (J N : ℝ) ≤ A * farTailLogScale N) :
    Tendsto (fun N => dyadicMean N (fun n => if
      ¬bRegular (cubicSmallCutoff N) (fun _ => linearSmallCap N) (Ioc 0 (J N)) n then 1 else 0))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (cubicRegularityError_tendsto_zero J hA hJ)
  · exact Eventually.of_forall fun N => by
      unfold dyadicMean
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro n hn
      split_ifs <;> norm_num
  · filter_upwards [farTailLogScale_tendsto_atTop.eventually_ge_atTop 1,
      linear_window_le_nat_eventually J hJ, eventually_ge_atTop 1] with N hx hJN hN
    have hx0 : 0 < farTailLogScale N := by linarith
    have hTr : (0 : ℝ) < cubicSmallCutoff N :=
      lt_of_lt_of_le (pow_pos hx0 3) (Nat.le_ceil _)
    have hT : 0 < cubicSmallCutoff N := by exact_mod_cast hTr
    have hh := regularity_exception_simple_bound (show 0 < N by omega) hT
      (pow_pos (by decide : 0 < 2) (linearSmallCap N)) (Ioc 0 (J N))
      (fun _ => linearSmallCap N) (fun j hj => (mem_Ioc.mp hj).2.trans hJN)
      (fun p hp => Nat.pow_le_pow_left (mem_smallPrimeWindow.mp hp).1.two_le _)
    simpa only [cubicRegularityError, Nat.card_Ioc, Nat.sub_zero, Nat.cast_pow,
      Nat.cast_ofNat] using hh

end
end LambertDigits.Digits.Foundation.Resonant

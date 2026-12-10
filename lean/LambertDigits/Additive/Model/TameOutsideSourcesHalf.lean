import LambertDigits.Additive.Model.TameOutsideSources
import LambertDigits.Poisson.Hits.OutsidePlus

/-!
# Outer f-sources on the full half-word family

Restoring the hit count requires eta=1/2. The existing deterministic
bound for the ceiling index gives U=floor(12Y). The moment factor is
then 24, with the same real threshold x0/C.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem cover_index_le_twelve_y_half {Y η : ℝ} (hY : 1 ≤ Y) (hη : η ≤ 1 / 2)
    {d n : ℕ} (hd : d ∈ words Y η) (hn : n ∈ probe Y) :
    coverIndex d n ≤ ⌊12 * Y⌋₊ := by
  have hdhalf : d ∈ words Y (1 / 2) := by
    refine mem_filter.mpr ⟨(mem_filter.mp hd).1, ?_⟩
    have hnear := dilations_restricted hd
    have hηD := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (D Y))
    nlinarith
  have hh := LambertDigits.Poisson.Hits.cover_index_le_five_y hY hdhalf hn
  apply (Nat.le_floor_iff (by positivity : 0 ≤ 12 * Y)).mpr
  linarith

def outsideErrorHalf (C : ℕ) (Y : ℝ) : ℝ :=
  24 * (3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
    Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))

theorem word_outside_mean_half_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {Y η : ℝ} (hY : 1 ≤ Y) (hη : η ≤ 1 / 2)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : TameParameters.x0 C Y < ell Y)
    {d : ℕ} (hd : d ∈ words Y η) :
    (∑ n ∈ probe Y, totalWeight Y n * outsideCellTest f (coverIndex d n)
      (TameParameters.LPrime C Y) (TameParameters.x0 C Y) (ell Y)) ≤
      outsideErrorHalf C Y := by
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
  have hfin := weighted_outside_cell_test_le f (probe Y) (dilations_pos hd)
    hmargin (show ell Y ≤ TameParameters.LPrime C Y by unfold TameParameters.LPrime; omega)
    (fun n hn => cover_index_le_twelve_y_half hY hη hd hn) (totalWeight Y)
    (by positivity : 0 ≤ 2 / N Y) hw0 hw1
  have htail := outside_sources_card_le hf C hC1 hC ⌊12 * Y⌋₊
    (TameParameters.x0 C Y)
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at htail
  change ((outsideSources f ⌊12 * Y⌋₊ (TameParameters.x0 C Y)).card : ℝ) ≤
    (3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) * (⌊12 * Y⌋₊ : ℝ) *
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2)) at htail
  have hdD : (d : ℝ) ≤ D Y := by exact_mod_cast dilations_le hd
  have hfactor : (d : ℝ) * (2 / N Y) ≤ 2 / Y := by
    calc
      _ ≤ (D Y : ℝ) * (2 / N Y) := mul_le_mul_of_nonneg_right hdD (by positivity)
      _ = _ := by unfold N; field_simp
  have hUfactor : (2 / Y) * (⌊12 * Y⌋₊ : ℝ) ≤ 24 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 12 * Y))
      (by positivity : 0 ≤ 2 / Y)
    have heq : (2 / Y) * (12 * Y) = 24 := by field_simp; norm_num
    exact h.trans_eq heq
  calc
    _ ≤ (d : ℝ) * (2 / N Y) * (outsideSources f ⌊12 * Y⌋₊ (TameParameters.x0 C Y)).card :=
      hfin
    _ ≤ (2 / Y) * (outsideSources f ⌊12 * Y⌋₊ (TameParameters.x0 C Y)).card :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ ≤ (2 / Y) * ((3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) * (⌊12 * Y⌋₊ : ℝ) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((2 / Y) * (⌊12 * Y⌋₊ : ℝ)) * ((3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) := by ring
    _ ≤ 24 * ((3 / 2 : ℝ) ^ (-((TameParameters.x0 C Y : ℝ) / C)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2))) :=
      mul_le_mul_of_nonneg_right hUfactor (by positivity)
    _ = _ := by unfold outsideErrorHalf; ring

theorem outside_mean_half_le {f : ℕ → ℕ} (hf : additive f) (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {Y η : ℝ} (hY : 1 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : TameParameters.x0 C Y < ell Y) :
    outsideMean f C Y η ≤ outsideErrorHalf C Y := by
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith)
  unfold outsideMean
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _d ∈ words Y η, outsideErrorHalf C Y :=
      sum_le_sum (fun d hd => word_outside_mean_half_le hf C hC1 hC hY hη1 hN hmargin hd)
    _ = outsideErrorHalf C Y * (M Y η : ℝ) := by simp [M, mul_comm]

theorem outside_error_half_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ outsideErrorHalf C Y := by
  unfold outsideErrorHalf
  positivity

theorem outside_error_half_tendsto (C : ℕ) (hC1 : 1 ≤ C) :
    Tendsto (outsideErrorHalf C) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := LambertDigits.Poisson.Hits.primeReciprocal_twelveY_upper
  let A : ℝ := B / 2 + momentError (3 / 2)
  have hCr : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have h2 : Tendsto (fun Y => 2 * lambda Y) atTop atTop :=
    lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hbound : Tendsto (fun Y => (24 * Real.exp A) * Real.exp (-(2 * lambda Y)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (24 * Real.exp A)
  apply squeeze_zero' (Eventually.of_forall (outside_error_half_nonneg C)) ?_ hbound
  filter_upwards [hB, lambda_tendsto.eventually_ge_atTop 0] with Y hBY hlam
  have hx : (8 * (C : ℝ) + 8) * lambda Y ≤ (TameParameters.x0 C Y : ℝ) := by
    simpa only [TameParameters.x0, TameParameters.K, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat] using
      Nat.le_ceil ((TameParameters.K C : ℝ) * lambda Y)
  have hxdiv : 8 * lambda Y ≤ (TameParameters.x0 C Y : ℝ) / C := by
    apply (le_div_iff₀ hCr).mpr
    nlinarith
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hmul1 := mul_le_mul_of_nonneg_left hxdiv hlog0
  have hmul2 := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 8 * lambda Y by positivity)
  have hexp : Real.log (3 / 2) * (-((TameParameters.x0 C Y : ℝ) / C)) +
      (1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2) ≤ A - 2 * lambda Y := by
    dsimp [A]
    nlinarith
  calc
    outsideErrorHalf C Y = 24 * Real.exp
        (Real.log (3 / 2) * (-((TameParameters.x0 C Y : ℝ) / C)) +
          (1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2)) := by
      unfold outsideErrorHalf
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 24 * Real.exp (A - 2 * lambda Y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (24 * Real.exp A) * Real.exp (-(2 * lambda Y)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem outside_mean_half_threshold {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      outsideMean f C Y η ≤ ε := by
  apply eventually_atTop.mp
  filter_upwards [(outside_error_half_tendsto C hC1).eventually (ge_mem_nhds hε),
    eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
    TameParameters.eventually_x0_lt_ell C] with Y hεY hY hN hmargin
  intro η hη0 hη1
  exact (outside_mean_half_le hf C hC1 hC hY hη0 hη1 hN hmargin).trans hεY

theorem outside_mean_half_tendsto {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) :
    Tendsto (fun Y => outsideMean f C Y (1 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall fun Y => outside_mean_nonneg f C Y (1 / 2))
    ?_ (outside_error_half_tendsto C hC1)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_four_Q_le_N,
    TameParameters.eventually_x0_lt_ell C] with Y hY hN hmargin
  exact outside_mean_half_le hf C hC1 hC hY (by norm_num) le_rfl hN hmargin

#print axioms cover_index_le_twelve_y_half
#print axioms outside_mean_half_le
#print axioms outside_error_half_tendsto
#check @outside_mean_half_threshold
#print axioms outside_mean_half_threshold
#check @outside_mean_half_tendsto
#print axioms outside_mean_half_tendsto

end LambertDigits.Additive.Model.TameModel

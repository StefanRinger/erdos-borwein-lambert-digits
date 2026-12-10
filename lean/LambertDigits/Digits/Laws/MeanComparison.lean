import LambertDigits.Digits.Laws.NormalFourier

/-! # Endpoint conventions for bounded complex averages -/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable def cesaroMeanFromOne (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Icc 1 N, a n) / (N : ℂ)

theorem sum_Icc_one_eq_range_boundary (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, a n) = (∑ n ∈ range N, a n) + a N - a 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]
    abel

theorem norm_cesaroMeanFromOne_sub_cesaroMean_le (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) :
    ‖cesaroMeanFromOne a N - cesaroMean a N‖ ≤ 2/(N : ℝ) := by
  have heq : cesaroMeanFromOne a N - cesaroMean a N = (a N - a 0)/(N : ℂ) := by
    rw [cesaroMeanFromOne, cesaroMean, ← sub_div, sum_Icc_one_eq_range_boundary]
    congr 1
    abel
  rw [heq, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact (norm_sub_le _ _).trans (by linarith [ha N, ha 0])

theorem cesaroMeanFromOne_sub_cesaroMean_tendsto_zero (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) :
    Tendsto (fun N => cesaroMeanFromOne a N - cesaroMean a N) atTop (𝓝 0) := by
  exact squeeze_zero_norm (norm_cesaroMeanFromOne_sub_cesaroMean_le a ha)
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))

theorem cesaroMeanFromOne_tendsto_iff (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) {c : ℂ} :
    Tendsto (cesaroMeanFromOne a) atTop (𝓝 c) ↔ Tendsto (cesaroMean a) atTop (𝓝 c) := by
  have hd := cesaroMeanFromOne_sub_cesaroMean_tendsto_zero a ha
  constructor
  · intro h
    have hh := h.sub hd
    simpa only [sub_zero, sub_sub_cancel] using hh
  · intro h
    have hh := hd.add h
    simpa only [zero_add, sub_add_cancel] using hh

theorem complex_logMean_of_cesaroMeanFromOne (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {c : ℂ} (h : Tendsto (cesaroMeanFromOne a) atTop (𝓝 c)) :
    Tendsto (logMean a) atTop (𝓝 c) := by
  exact complex_logMean_of_cesaro a ha ((cesaroMeanFromOne_tendsto_iff a ha).mp h)

end LambertDigits.Digits.Laws

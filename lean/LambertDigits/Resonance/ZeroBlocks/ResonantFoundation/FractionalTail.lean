import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FractionalProfile
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Actual fractional tails, summability, and finite exceptional-set bounds

The summatory hypothesis is imposed on the fractional coefficient profile.
It implies convergence of both geometric series, and fractional subadditivity
is proved by finite sums and an actual limit. The last bound counts the literal
indices where the original infinite far tail exceeds a positive threshold.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology

noncomputable section

theorem finite_sum_rpow_le {α : Type*} (S : Finset α) (f : α → ℝ)
    (h0 : ∀ x, 0 ≤ f x) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (∑ x ∈ S, f x) ^ η ≤ ∑ x ∈ S, (f x) ^ η := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow hη.ne']
  | @insert x S hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (Real.rpow_add_le_add_rpow (h0 x) (sum_nonneg (fun x hx => h0 x))
        hη.le hη1).trans (add_le_add le_rfl ih)

theorem tsum_rpow_le_of_summable (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : Summable f) (hsp : Summable (fun n => (f n) ^ η)) :
    (∑' n, f n) ^ η ≤ ∑' n, (f n) ^ η := by
  have hlim := (Real.continuous_rpow_const hη.le).tendsto (∑' n, f n)
  exact le_of_tendsto_of_tendsto (hlim.comp hs.tendsto_sum_tsum_nat)
    hsp.tendsto_sum_tsum_nat
    (Eventually.of_forall (fun K => finite_sum_rpow_le (range K) f h0 hη hη1))

theorem summable_of_summable_fractional (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsp : Summable (fun n => (f n) ^ η)) : Summable f := by
  have he : ∀ᶠ n in atTop, (f n) ^ η < 1 :=
    hsp.tendsto_atTop_zero.eventually_lt_const (by norm_num)
  apply hsp.of_norm_bounded_eventually_nat
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 n)]
  have hf1 : f n ≤ 1 := by
    by_contra hh
    have hlt := Real.one_lt_rpow (lt_of_not_ge hh) hη
    linarith
  exact Real.self_le_rpow_of_le_one (h0 n) hf1 hη1

theorem div_nat_pow_rpow {x b η : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (n : ℕ) :
    (x / b ^ n) ^ η = x ^ η / (b ^ η) ^ n := by
  rw [Real.div_rpow hx (pow_nonneg hb _)]
  congr 1
  rw [← Real.rpow_natCast_mul hb n η, mul_comm (n : ℝ) η,
    Real.rpow_mul_natCast hb η n]

theorem summable_series_of_fractional_prefix (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η C b : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hb : 1 < b) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum (fun n => (f n) ^ η) X ≤
      C * X * (1 + Real.log X) ^ k) :
    Summable (fun n : ℕ => f n / b ^ n) := by
  have hb0 : 0 ≤ b := by linarith
  have hs := summable_real_series_of_prefix_bound (fun n => (f n) ^ η)
    (fun n => Real.rpow_nonneg (h0 n) η) hC (Real.one_lt_rpow hb hη) k hprefix
  apply summable_of_summable_fractional _
    (fun n => div_nonneg (h0 n) (pow_nonneg hb0 _)) hη hη1
  exact hs.congr (fun n => (div_nat_pow_rpow (h0 n) hb0 n).symm)

theorem realFarTail_rpow_le (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η b : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hb : 1 < b)
    (hs : Summable (fun n : ℕ => f n / b ^ n))
    (hsp : Summable (fun n : ℕ => (f n) ^ η / (b ^ η) ^ n)) (n J : ℕ) :
    (realFarTail f b n J) ^ η ≤ realFarTail (fun m => (f m) ^ η) (b ^ η) n J := by
  have hb0 : 0 < b := by linarith
  have hbp : 0 < b ^ η := Real.rpow_pos_of_pos hb0 η
  have ht := summable_realFarTail_terms hb0.ne' hs n J
  have htp := summable_realFarTail_terms hbp.ne' hsp n J
  have htp' : Summable (fun q : ℕ => (f (n + J + q + 1) / b ^ (J + q + 1)) ^ η) :=
    htp.congr (fun q => (div_nat_pow_rpow (h0 _) hb0.le _).symm)
  have hh := tsum_rpow_le_of_summable
    (fun q : ℕ => f (n + J + q + 1) / b ^ (J + q + 1))
    (fun q => div_nonneg (h0 _) (pow_nonneg hb0.le _)) hη hη1 ht htp'
  simpa only [realFarTail, div_nat_pow_rpow (h0 _) hb0.le] using hh

theorem dyadic_fractional_realFarTail_mean_le (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η C b : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hb : 1 < b) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum (fun n => (f n) ^ η) X ≤
      C * X * (1 + Real.log X) ^ k)
    {N : ℕ} (hN : 0 < N) (J : ℕ) :
    (∑ n ∈ Ioc N (2 * N), (realFarTail f b n J) ^ η) / N ≤
      3 * C * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
        ((J + 2 : ℕ) : ℝ) ^ (k + 1) / (b ^ η) ^ J *
          polynomialGeometricConstant (b ^ η) (k + 1) := by
  have hbp := Real.one_lt_rpow hb hη
  have hsp := summable_real_series_of_prefix_bound (fun n => (f n) ^ η)
    (fun n => Real.rpow_nonneg (h0 n) η) hC hbp k hprefix
  have hs := summable_series_of_fractional_prefix f h0 hη hη1 hC hb k hprefix
  calc
    _ ≤ (∑ n ∈ Ioc N (2 * N), realFarTail (fun m => (f m) ^ η) (b ^ η) n J) / N := by
      exact div_le_div_of_nonneg_right
        (sum_le_sum (fun n hn => realFarTail_rpow_le f h0 hη hη1 hb hs hsp n J))
        (Nat.cast_nonneg _)
    _ ≤ _ := dyadic_realFarTail_mean_le _ (fun n => Real.rpow_nonneg (h0 n) η)
      hC hbp k hprefix hN J

theorem finite_fractional_markov (S : Finset ℕ) (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (((S.filter (fun n => δ < F n)).card : ℕ) : ℝ) * δ ^ η ≤
      ∑ n ∈ S, (F n) ^ η := by
  classical
  calc
    _ = ∑ _n ∈ S.filter (fun n => δ < F n), δ ^ η := by simp
    _ ≤ ∑ n ∈ S.filter (fun n => δ < F n), (F n) ^ η := by
      apply sum_le_sum
      intro n hn
      exact (Real.rpow_lt_rpow hδ.le (mem_filter.mp hn).2 hη).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n hn hnot => Real.rpow_nonneg (hF n) η)

theorem dyadic_farTail_exception_fraction_le (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {η C b δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C)
    (hb : 1 < b) (hδ : 0 < δ) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum (fun n => (f n) ^ η) X ≤
      C * X * (1 + Real.log X) ^ k)
    {N : ℕ} (hN : 0 < N) (J : ℕ) :
    (((Ioc N (2 * N)).filter (fun n => δ < realFarTail f b n J)).card : ℝ) / N ≤
      (3 * C * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
        ((J + 2 : ℕ) : ℝ) ^ (k + 1) / (b ^ η) ^ J *
          polynomialGeometricConstant (b ^ η) (k + 1)) / δ ^ η := by
  classical
  have hh := finite_fractional_markov (Ioc N (2 * N)) (fun n => realFarTail f b n J)
    (fun n => realFarTail_nonneg h0 (by linarith : 0 ≤ b) n J) hη hδ
  have hd : 0 < δ ^ η := Real.rpow_pos_of_pos hδ η
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  apply (le_div_iff₀ hd).mpr
  calc
    _ = ((((Ioc N (2 * N)).filter (fun n => δ < realFarTail f b n J)).card : ℝ) * δ ^ η) / N := by ring
    _ ≤ (∑ n ∈ Ioc N (2 * N), (realFarTail f b n J) ^ η) / N :=
      div_le_div_of_nonneg_right hh hNp.le
    _ ≤ _ := dyadic_fractional_realFarTail_mean_le f h0 hη hη1 hC hb k hprefix hN J

end
end LambertDigits.Digits.Foundation.Resonant

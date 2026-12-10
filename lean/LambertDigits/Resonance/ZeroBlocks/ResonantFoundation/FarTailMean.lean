import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASeriesBuffer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Actual far-tail means from a summatory coefficient bound

The coefficient function and the geometric base are real. This lets the same
finite/infinite calculation apply to a fractional moment of a natural-valued
multiplicative profile. The hypotheses concern the literal prefix sum only;
the tail, its summability, and the shifted dyadic mean are proved here.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

def realPrefixSum (f : ℕ → ℝ) (X : ℕ) : ℝ := ∑ m ∈ Ioc 0 X, f m

def realFarTail (f : ℕ → ℝ) (b : ℝ) (n J : ℕ) : ℝ :=
  ∑' q : ℕ, f (n + J + q + 1) / b ^ (J + q + 1)

def polynomialGeometricConstant (b : ℝ) (k : ℕ) : ℝ :=
  ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ k / b ^ (q + 1)

theorem summable_polynomial_geometric {b : ℝ} (hb : 1 < b) (k : ℕ) :
    Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) ^ k / b ^ (q + 1)) := by
  have hr : ‖b⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact (inv_lt_one₀ (by linarith)).mpr hb
  have hs := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (r := b⁻¹) k hr)
  simpa only [div_eq_mul_inv, inv_pow] using hs

theorem polynomialGeometricConstant_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ polynomialGeometricConstant b k := by
  exact tsum_nonneg (fun q => by positivity)

theorem realPrefixSum_nonneg (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (X : ℕ) :
    0 ≤ realPrefixSum f X := sum_nonneg (fun _ _ => h0 _)

theorem term_le_realPrefixSum (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {m : ℕ} (hm : 0 < m) : f m ≤ realPrefixSum f m := by
  unfold realPrefixSum
  exact single_le_sum (fun x _ => h0 x) (mem_Ioc.mpr ⟨hm, le_rfl⟩)

theorem summable_real_series_of_prefix_bound (f : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ f n) {C b : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum f X ≤ C * X * (1 + Real.log X) ^ k) :
    Summable (fun n : ℕ => f n / b ^ n) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (h0 _) (by positivity)) _
    ((summable_polynomial_geometric hb (k + 1)).mul_left C)
  intro n
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hl : 1 + Real.log (n + 1 : ℕ) ≤ (n + 1 : ℕ) := by
    linarith [Real.log_le_sub_one_of_pos hn]
  have hl0 : 0 ≤ 1 + Real.log (n + 1 : ℕ) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    linarith
  have hp := hprefix (n + 1) (by omega)
  have hterm := term_le_realPrefixSum f h0 (by omega : 0 < n + 1)
  have hpow := pow_le_pow_left₀ hl0 hl k
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hn.le)
  have hbound : f (n + 1) ≤ C * ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
    calc
      _ ≤ C * (n + 1 : ℕ) * (1 + Real.log (n + 1 : ℕ)) ^ k := hterm.trans hp
      _ ≤ C * (n + 1 : ℕ) * ((n + 1 : ℕ) : ℝ) ^ k := hmul
      _ = _ := by rw [pow_succ]; ring
  have hh := div_le_div_of_nonneg_right hbound (show 0 ≤ b ^ (n + 1) by positivity)
  simpa only [mul_div_assoc] using hh

theorem summable_realFarTail_terms {f : ℕ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hs : Summable (fun n : ℕ => f n / b ^ n)) (n J : ℕ) :
    Summable (fun q : ℕ => f (n + J + q + 1) / b ^ (J + q + 1)) := by
  have hh := ((summable_nat_add_iff (n + J + 1)).mpr hs).mul_left (b ^ n)
  apply hh.congr
  intro q
  rw [show q + (n + J + 1) = n + (J + q + 1) by omega, pow_add]
  simp only [Nat.add_assoc]
  field_simp

theorem realFarTail_nonneg {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    {b : ℝ} (hb : 0 ≤ b) (n J : ℕ) : 0 ≤ realFarTail f b n J :=
  tsum_nonneg (fun _q => div_nonneg (h0 _) (pow_nonneg hb _))

theorem shifted_dyadic_sum_le_prefix (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    (N j : ℕ) :
    (∑ n ∈ Ioc N (2 * N), f (n + j)) ≤ realPrefixSum f (2 * N + j) := by
  calc
    _ = ∑ m ∈ (Ioc N (2 * N)).image (fun n => n + j), f m := by
      rw [sum_image]
      intro x hx y hy hxy
      dsimp only at hxy
      omega
    _ ≤ ∑ m ∈ Ioc 0 (2 * N + j), f m := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hn' := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro m hm hnot
        exact h0 m

theorem shifted_dyadic_sum_le_polynomial (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum f X ≤ C * X * (1 + Real.log X) ^ k)
    {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (∑ n ∈ Ioc N (2 * N), f (n + j)) ≤
      3 * C * N * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
        ((j + 1 : ℕ) : ℝ) ^ (k + 1) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : (0 : ℝ) < (2 * N + j : ℕ) := by positivity
  have hy : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
  have hz : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hL : 1 ≤ 1 + Real.log ((2 * N + 1 : ℕ) : ℝ) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ (2 * N + 1 : ℕ) by exact_mod_cast (show 1 ≤ 2 * N + 1 by omega))
    linarith
  have hnat : 2 * N + j ≤ (2 * N + 1) * (j + 1) := by nlinarith
  have hlog := Real.log_le_log hx (show ((2 * N + j : ℕ) : ℝ) ≤
      ((2 * N + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) by exact_mod_cast hnat)
  rw [Real.log_mul hy.ne' hz.ne'] at hlog
  have hzlog := Real.log_le_sub_one_of_pos hz
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlj := mul_nonneg (sub_nonneg.mpr hL) hj
  have hlogbound : 1 + Real.log ((2 * N + j : ℕ) : ℝ) ≤
      (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) := by
    push_cast at hlog hzlog hlj ⊢
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log ((2 * N + j : ℕ) : ℝ) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ (2 * N + j : ℕ) by exact_mod_cast (show 1 ≤ 2 * N + j by omega))
    linarith
  have hsize : ((2 * N + j : ℕ) : ℝ) ≤ 3 * N * ((j + 1 : ℕ) : ℝ) := by
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    nlinarith
  calc
    _ ≤ realPrefixSum f (2 * N + j) := shifted_dyadic_sum_le_prefix f h0 N j
    _ ≤ C * (2 * N + j : ℕ) * (1 + Real.log ((2 * N + j : ℕ) : ℝ)) ^ k :=
      hprefix _ (by omega)
    _ ≤ (C * (3 * N * ((j + 1 : ℕ) : ℝ))) *
        ((1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ)) ^ k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsize hC)
        (pow_le_pow_left₀ hlog0 hlogbound k) (pow_nonneg hlog0 _)
        (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem sum_realFarTail_eq_tsum {f : ℕ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hs : Summable (fun n : ℕ => f n / b ^ n)) (N J : ℕ) :
    (∑ n ∈ Ioc N (2 * N), realFarTail f b n J) =
      ∑' q : ℕ, (∑ n ∈ Ioc N (2 * N), f (n + (J + q + 1))) / b ^ (J + q + 1) := by
  unfold realFarTail
  rw [← Summable.tsum_finsetSum (fun n hn => summable_realFarTail_terms hb hs n J)]
  apply tsum_congr
  intro q
  simp only [div_eq_mul_inv, sum_mul, Nat.add_assoc]

theorem dyadic_realFarTail_mean_le (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (k : ℕ)
    (hprefix : ∀ X > 0, realPrefixSum f X ≤ C * X * (1 + Real.log X) ^ k)
    {N : ℕ} (hN : 0 < N) (J : ℕ) :
    (∑ n ∈ Ioc N (2 * N), realFarTail f b n J) / N ≤
      3 * C * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
        ((J + 2 : ℕ) : ℝ) ^ (k + 1) / b ^ J * polynomialGeometricConstant b (k + 1) := by
  have hb0 : 0 < b := by linarith
  have hs := summable_real_series_of_prefix_bound f h0 hC hb k hprefix
  let A := 3 * C * N * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
        ((J + 2 : ℕ) : ℝ) ^ (k + 1) / b ^ J
  have hL : 0 ≤ 1 + Real.log ((2 * N + 1 : ℕ) : ℝ) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ (2 * N + 1 : ℕ) by exact_mod_cast (show 1 ≤ 2 * N + 1 by omega))
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (q : ℕ) : (∑ n ∈ Ioc N (2 * N), f (n + (J + q + 1))) /
      b ^ (J + q + 1) ≤ A * (((q + 1 : ℕ) : ℝ) ^ (k + 1) / b ^ (q + 1)) := by
    have hp := shifted_dyadic_sum_le_polynomial f h0 hC k hprefix hN (J + q + 1)
    have hnat : J + q + 1 + 1 ≤ (J + 2) * (q + 1) := by nlinarith
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (J + q + 1 + 1 : ℕ) by positivity)
      (show ((J + q + 1 + 1 : ℕ) : ℝ) ≤ ((J + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) by exact_mod_cast hnat) (k + 1)
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 3 * C * N * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k by positivity)
    calc
      _ ≤ (3 * C * N * (1 + Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ k *
          (((J + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) ^ (k + 1)) / b ^ (J + q + 1) :=
        div_le_div_of_nonneg_right (hp.trans hmul) (by positivity)
      _ = _ := by
        dsimp [A]
        rw [show J + q + 1 = J + (q + 1) by omega, pow_add, mul_pow]
        field_simp [hb0.ne']
        simp only [pow_add, pow_succ]
        ring
  have hm := (summable_polynomial_geometric hb (k + 1)).mul_left A
  have hsum := Summable.of_nonneg_of_le
    (fun q => div_nonneg (sum_nonneg (fun n hn => h0 _)) (by positivity)) hpoint hm
  have hle := hsum.tsum_le_tsum hpoint hm
  rw [tsum_mul_left] at hle
  change _ ≤ A * polynomialGeometricConstant b (k + 1) at hle
  rw [sum_realFarTail_eq_tsum hb0.ne' hs]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hN0).mpr
  calc
    _ ≤ A * polynomialGeometricConstant b (k + 1) := hle
    _ = _ := by dsimp [A]; ring

theorem aSeriesFarTail_eq_realFarTail (g : ℕ → ℕ) (B n J : ℕ) :
    aSeriesFarTail g B n J = realFarTail (fun m => (g m : ℝ)) B n J := rfl

end
end LambertDigits.Digits.Foundation.Resonant

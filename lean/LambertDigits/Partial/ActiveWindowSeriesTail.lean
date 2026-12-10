

import LambertDigits.Partial.PeriodicSourceWeights
import LambertDigits.NumberFields.Galois.SeriesRemainderAdapter
import LambertDigits.Binary.ProxyWindowError

/-! # The existing deterministic Fourier remainder for active CAP windows -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cut_scaled_prefix_eq_active (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r m N : ℕ) :
    ((c ^ r : ℕ) : ℝ) ^ m *
        (∑ n ∈ Ioc 0 N, ((d.cut sites k hk).factors.coeff n : ℝ) /
          ((c ^ r : ℕ) : ℝ) ^ n) =
      ∑ n ∈ Ioc 0 N, (c : ℝ) ^ (((r * m : ℕ) : ℤ) - d.activeProxyHeight r n) *
        d.capSourceWeight sites k hk n := by
  rw [mul_sum]
  exact sum_congr rfl (fun n hn => d.cut_scaled_source_eq_active sites hprime k hk
    r m n (mem_Ioc.mp hn).1)

/-- This uses the existing integer-left-cancellation and geometric-right-tail
theorem for an arbitrary height, followed by the proved polynomial series tail. -/
theorem cap_fourier_finite_window_error_le (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r : ℕ) (hr : 0 < r) (b : ℕ)
    (hden : ∀ n : ℕ, ∃ z : ℤ, (c : ℝ) ^ b * d.capSourceWeight sites k hk n = z)
    (A : ℝ) (hA : 0 ≤ A) (hweight : ∀ n : ℕ, |d.capSourceWeight sites k hk n| ≤ A)
    (J : ℕ) (hJ : b ≤ J) (h : ℤ) (N : ℕ) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 2 * m ≤ N) :
    (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
          (d.activeProxyHeight r) (d.capSourceWeight sites k hk) J (r * m))‖) ≤
      (2 * Real.pi * |(h : ℝ)|) * A * N * ((c : ℝ)⁻¹) ^ J +
        (M.card : ℝ) * ((2 * Real.pi * |(h : ℝ)|) *
          polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
            (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ N) := by
  let F : ℝ := 2 * Real.pi * |(h : ℝ)|
  let C : ℝ := ∏ p ∈ d.factors.S₀, d.factors.C p
  let T := polynomialSqrtTail ((c ^ r : ℕ) : ℝ) C ⌈d.factors.K⌉₊ N
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow hr.ne' c)
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_prod₀ (fun p hp => d.factors.one_le_C p hp))
  have hnear := proxyWindow_fourier_window_le d.two_le_c
    (M.image (fun m => r * m)) (Ioc 0 N) (d.activeProxyHeight r)
    (d.capSourceWeight sites k hk) (fun n _ => hden n) hA (fun n _ => hweight n) J hJ h
  rw [sum_image (fun a _ b _ he => Nat.eq_of_mul_eq_mul_left hr he),
    Nat.card_Ioc, Nat.sub_zero] at hnear
  have hper (m : ℕ) (hm : m ∈ M) :
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
          (d.activeProxyHeight r) (d.capSourceWeight sites k hk) J (r * m))‖ ≤
      F * T + ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
        ∑ n ∈ Ioc 0 N, (c : ℝ) ^ (((r * m : ℕ) : ℤ) - d.activeProxyHeight r n) *
          d.capSourceWeight sites k hk n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
          (d.activeProxyHeight r) (d.capSourceWeight sites k hk) J (r * m))‖ := by
    have hfar := series_phase_prefix_error_le hB hC ⌈d.factors.K⌉₊
      (d.cut sites k hk).factors.coeff ((d.cut sites k hk).factors.summable_seriesTerms hB)
      (fun n hn => (d.cut sites k hk).factors.polynomial_bound hn) h m N (hM m hm)
    have hidentity := d.cut_scaled_prefix_eq_active sites hprime k hk r m N
    have hfar' : ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
          ∑ n ∈ Ioc 0 N, (c : ℝ) ^ (((r * m : ℕ) : ℤ) - d.activeProxyHeight r n) *
            d.capSourceWeight sites k hk n)‖ ≤ F * T := by
      rw [← hidentity, ← mul_assoc]
      exact hfar
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfar' le_rfl)
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  exact hsum.trans ((add_le_add le_rfl hnear).trans_eq (by dsimp [F, T, C]; ring))

#print axioms cap_fourier_finite_window_error_le
end LambertDigits.NumberFields.Galois.PartiallyActiveData

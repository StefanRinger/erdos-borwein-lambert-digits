

import LambertDigits.Partial.ActiveWindowCounts
import LambertDigits.Partial.ActiveWindowSeriesTail
import LambertDigits.Pairs.Arithmetic.UnitWindowTail

/-! # The complete power orbit from the actual active source windows -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

def capFourierWindowMean (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L ψ : ℕ) (h : ℤ) (J : ℕ) (Y : ℝ) : ℂ :=
  (phasePeriod r t : ℂ) / (Y : ℂ) *
    ∑ m ∈ phasePositions (phasePeriod r t) ψ Y,
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J m)

theorem exists_capFourierWindow_approximation (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hperiod : d.cutPeriod sites k ∣ L) (h : ℤ) :
    ∃ b : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ J : ℕ, b ≤ J → ∀ ψ : ℕ,
      ∀ᶠ Y : ℝ in atTop,
        ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
            (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) h Y -
          d.capFourierWindowMean sites k hk r L ψ h J Y‖ ≤
            K * ((c : ℝ)⁻¹) ^ J + d.capFourierTailBound r h Y := by
  obtain ⟨b, hden⟩ := d.exists_capSourceWeight_denominator sites hprime k hk
  obtain ⟨A, hA, hw⟩ := d.exists_capSourceWeight_bound sites hprime k hk
  let F : ℝ := 2 * Real.pi * |(h : ℝ)|
  let K : ℝ := 6 * r * (phasePeriod r t : ℝ) * F * A
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨b, K, by dsimp [K]; positivity, ?_⟩
  intro J hJ ψ
  filter_upwards [eventually_ge_atTop (1 : ℝ), d.active_window_sources_eventually r hr J]
    with Y hY hsource
  have hY0 : 0 < Y := by linarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let M := phasePositions (phasePeriod r t) ψ Y
  let N := ⌊6 * (r : ℝ) * Y⌋₊
  let C : ℝ := ∏ p ∈ d.factors.S₀, d.factors.C p
  let T := polynomialSqrtTail ((c ^ r : ℕ) : ℝ) C ⌈d.factors.K⌉₊ N
  let R := ((c : ℝ)⁻¹) ^ J
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_prod₀ (fun p hp => d.factors.one_le_C p hp))
  have hT : 0 ≤ T := polynomialSqrtTail_nonneg hC _ _
  have hN : (N : ℝ) ≤ 6 * r * Y := Nat.floor_le (by positivity)
  have hM : (M.card : ℝ) ≤ 2 * Y := by
    have hb : M.card ≤ ⌊2 * Y⌋₊ := (card_filter_le _ _).trans
      (by simp only [Nat.card_Ioc]; omega)
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  have hmY (m : ℕ) (hm : m ∈ M) : (m : ℝ) ≤ 2 * Y :=
    (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2).trans
      (Nat.floor_le (by positivity))
  have hmN (m : ℕ) (hm : m ∈ M) : 2 * m ≤ N := by
    apply Nat.le_floor
    have hh := hmY m hm
    have hm := mul_le_mul_of_nonneg_right hrR hY0.le
    push_cast
    nlinarith
  have hwindow (m : ℕ) (hm : m ∈ M) :
      d.capWindowArgument sites k hk r L J m = proxyWindowPrefix c (Ioc 0 N)
        (d.activeProxyHeight r) (d.capSourceWeight sites k hk) J (r * m) := by
    apply d.capWindowArgument_eq_prefix sites k hk r L hL hperiod J m N
    intro j hj n _ hn
    exact hsource m (hmY m hm) j (mem_Ioc.mp hj).2 n hn
  have hb := d.cap_fourier_finite_window_error_le sites hprime k hk r hr
    b hden A hA.le hw J hJ h N M hmN
  have hs : (∑ m ∈ M,
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff)) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J m)‖) ≤
      F * A * N * R + M.card * (F * T) := by
    have heq := sum_congr (s₁ := M) (s₂ := M) rfl (fun m hm =>
      congrArg (fun v : ℝ => ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
        (((c ^ r : ℕ) : ℝ) ^ m * LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r)
          (d.cut sites k hk).factors.coeff)) - LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * v)‖)
        (hwindow m hm))
    rw [heq]
    simpa only [F, R, T, C, mul_assoc] using hb
  have hnorm := norm_normalized_sum_sub_le (phasePeriod r t) M
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff)))
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J m)) hY0
  change _ ≤ _ at hnorm
  apply hnorm.trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  have hnear := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
    (mul_nonneg hF hA.le)) (show 0 ≤ R by positivity)
  have hfar := mul_le_mul_of_nonneg_right hM (mul_nonneg hF hT)
  apply (mul_le_mul_of_nonneg_left (add_le_add hnear hfar) (by positivity)).trans_eq
  dsimp only [K, R, F, T, C, N, capFourierTailBound]
  field_simp

#print axioms exists_capFourierWindow_approximation
end LambertDigits.NumberFields.Galois.PartiallyActiveData

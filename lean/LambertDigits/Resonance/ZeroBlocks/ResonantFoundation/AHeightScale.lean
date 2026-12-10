import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightDecay
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGoodClasses
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RegularityCounting

/-!
# Natural quarter-height caps and cubic small-prime cutoffs for A

The actual preliminary height predicate is connected to the proved maximal
moment estimate. The atom loss and the finite prime-square tail are shown
to vanish under the explicit scales height=floor(lambda^(1/4)), T>=lambda^3,
J=O(lambda). No final exceptional-mass hypothesis is used.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter
open scoped Topology Classical

noncomputable section

def quarterHeightCap (x : ℝ) : ℕ := ⌊x ^ (1 / 4 : ℝ)⌋₊

theorem not_aHeightGood_quarter_iff (G e : ℕ → ℕ) (c T J a : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ¬aHeightGood G e c T J (quarterHeightCap x) a ↔
      ∃ j ∈ Ioc 0 J, x ^ (1 / 4 : ℝ) < (cappedSmallHeight G c T e (a + j) : ℝ) := by
  simp only [aHeightGood, aSmallHeight, quarterHeightCap, not_forall, not_le,
    exists_prop,
    Nat.floor_lt (Real.rpow_nonneg hx _)]

theorem aHeightGood_bad_mass_tendsto_zero (G : ℕ → ℕ) (c K : ℕ)
    (hc : 1 ≤ c) (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {s : ℝ} (hs : 0 < s) (hsmall : Real.exp (s * K) ≤ 3 / 2)
    (T Q J : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hQpos : ∀ n, 0 < Q n) (hQ : ∀ n, SmallPrimeModulus (T n) (e n) (Q n))
    (A : ℝ) (hJ : ∀ᶠ n in atTop, (J n : ℝ) ≤ A * lam n) :
    Tendsto (fun n => (((range (Q n)).filter (fun a =>
      ¬aHeightGood G (e n) c (T n) (J n) (quarterHeightCap (lam n)) a)).card : ℝ) / Q n)
      atTop (𝓝 0) := by
  have hsize : ∀ᶠ n in atTop, (((Ioc 0 (J n)).card : ℕ) : ℝ) ≤ A * (lam n) ^ 1 := by
    simpa only [Nat.card_Ioc, Nat.sub_zero, pow_one] using hJ
  have hh := cappedSmallHeight_maximal_mass_tendsto_zero G c K hc hG hs hsmall
    T Q e (fun n => Ioc 0 (J n)) lam hlam hQpos hQ A 1 hsize
  apply hh.congr'
  filter_upwards [hlam.eventually_ge_atTop 0] with n hn
  simp only [not_aHeightGood_quarter_iff G (e n) c (T n) (J n) _ hn,
    one_div_mul_eq_div]

theorem quarter_cap_atom_le {x C atom : ℝ} (hx : 1 ≤ x) (_hC : 0 ≤ C)
    (ha0 : 0 ≤ atom) (ha : atom ≤ C / Real.sqrt x) (W : ℕ) :
    ((W + quarterHeightCap x : ℕ) : ℝ) * atom ≤
      ((W : ℝ) + 1) * C * x ^ (-(1 / 4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hq1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hfloor : (quarterHeightCap x : ℝ) ≤ x ^ (1 / 4 : ℝ) := Nat.floor_le hq0
  have htop : ((W + quarterHeightCap x : ℕ) : ℝ) ≤
      ((W : ℝ) + 1) * x ^ (1 / 4 : ℝ) := by
    push_cast
    have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    nlinarith
  calc
    _ ≤ (((W : ℝ) + 1) * x ^ (1 / 4 : ℝ)) * (C / Real.sqrt x) :=
      mul_le_mul htop ha ha0 (by positivity)
    _ = ((W : ℝ) + 1) * C * (x ^ (1 / 4 : ℝ) / Real.sqrt x) := by ring
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
      norm_num

theorem quarter_height_atom_loss_tendsto_zero (lam atom : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop) {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ᶠ n in atTop, 0 ≤ atom n)
    (ha : ∀ᶠ n in atTop, atom n ≤ C / Real.sqrt (lam n)) (width r Δ : ℕ) :
    Tendsto (fun n => ((width + quarterHeightCap (lam n) + r * Δ : ℕ) : ℝ) * atom n)
      atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlam
  have hh := hp.const_mul (((width + r * Δ : ℕ) : ℝ) + 1) |>.const_mul C
  simp only [mul_zero, Function.comp_apply] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [ha0] with n hn
    exact mul_nonneg (Nat.cast_nonneg _) hn
  · filter_upwards [ha0, ha, hlam.eventually_ge_atTop 1] with n hn0 hn hln
    have h := quarter_cap_atom_le hln hC hn0 hn (width + r * Δ)
    convert! h using 1 <;> push_cast <;> ring

theorem cubic_prime_square_tail_le {x A : ℝ} (hx : 1 ≤ x) (_hA : 0 ≤ A)
    {J T z : ℕ} (hJ : (J : ℝ) ≤ A * x) (hT : x ^ 3 ≤ (T : ℝ)) :
    (J : ℝ) ^ 2 * (∑ p ∈ middleWindow T z, (1 : ℝ) / (p : ℝ) ^ 2) ≤ A ^ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by
    have hTr : (0 : ℝ) < T := lt_of_lt_of_le (pow_pos hx0 3) hT
    exact_mod_cast hTr
  have hsq : (J : ℝ) ^ 2 ≤ A ^ 2 * x ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg J) hJ 2
  calc
    _ ≤ (J : ℝ) ^ 2 * (1 / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (prime_square_tail_le hT0) (sq_nonneg _)
    _ ≤ (A ^ 2 * x ^ 2) * (1 / (T : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ ≤ (A ^ 2 * x ^ 2) * (1 / x ^ 3) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hx0 3) hT) (by positivity)
    _ = A ^ 2 / x := by field_simp

theorem cubic_prime_square_error_tendsto_zero (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop) (J T z : ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ᶠ n in atTop, (J n : ℝ) ≤ A * lam n)
    (hT : ∀ᶠ n in atTop, (lam n) ^ 3 ≤ (T n : ℝ)) :
    Tendsto (fun n => (J n : ℝ) ^ 2 *
      (∑ p ∈ middleWindow (T n) (z n), (1 : ℝ) / (p : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hlim := hlam.inv_tendsto_atTop.const_mul (A ^ 2)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hlim
  filter_upwards [hJ, hT, hlam.eventually_ge_atTop 1] with n hnJ hnT hn1
  change (J n : ℝ) ^ 2 * (∑ p ∈ middleWindow (T n) (z n), (1 : ℝ) / (p : ℝ) ^ 2) ≤
    A ^ 2 * (lam n)⁻¹
  simpa only [div_eq_mul_inv] using cubic_prime_square_tail_le hn1 hA hnJ hnT

theorem cubic_ceil_cutoff_admissible (x : ℝ) : x ^ 3 ≤ (⌈x ^ 3⌉₊ : ℝ) := Nat.le_ceil _

end
end LambertDigits.Digits.Foundation.Resonant

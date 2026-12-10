import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FiniteEulerBound
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# An elementary fractional-moment prefix bound for actual multiplicative profiles

The divisor convolution is summed exactly, the divisor mean is bounded by a
harmonic sum, and the repeated-prime reciprocal mass is bounded by the finite
Euler argument. Thus the final prefix estimate is instantiated for the actual
prime-factor product, with no mean-value hypothesis for that product.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset

noncomputable section

theorem sum_inv_Ioc_eq_harmonic (X : ℕ) :
    (∑ d ∈ Ioc 0 X, (1 : ℝ) / (d : ℝ)) = harmonic X := by
  have hset : Ioc 0 X = Icc 1 X := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hset, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem sum_divisorAF_le (X : ℕ) :
    (∑ m ∈ Ioc 0 X, divisorAF m) ≤ (X : ℝ) * (1 + Real.log X) := by
  have hid := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div X
  have heq : (∑ m ∈ Ioc 0 X, divisorAF m) = ∑ d ∈ Ioc 0 X, ((X / d : ℕ) : ℝ) := by
    change (∑ m ∈ Ioc 0 X, ((ArithmeticFunction.sigma 0 m : ℕ) : ℝ)) = _
    exact_mod_cast hid
  rw [heq]
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, (X : ℝ) / d := sum_le_sum (fun d hd => Nat.cast_div_le)
    _ = (X : ℝ) * (∑ d ∈ Ioc 0 X, (1 : ℝ) / d) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ = (X : ℝ) * (harmonic X : ℝ) := by rw [sum_inv_Ioc_eq_harmonic]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (Nat.cast_nonneg X)

theorem profileAF_prefix_le_exp (W : ℕ → ℝ) (hW0 : W 0 = 1)
    (hW : ∀ v, 0 ≤ W v) (hW1 : W 1 ≤ 2)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 2)
    (hbound : ∀ v, 2 ≤ v → W v ≤ C * r ^ v) {X : ℕ} (hX : 0 < X) :
    realPrefixSum (profileAF W) X ≤ Real.exp (9 * C) * X * (1 + Real.log X) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX1]
  have hmajor : realPrefixSum (profileAF W) X ≤
      ∑ n ∈ Ioc 0 X, (repeatedAF W * divisorAF) n := by
    unfold realPrefixSum
    rw [mul_comm]
    exact sum_le_sum (fun n hn => profileAF_le_divisor_convolution W hW0 hW hW1 n)
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum] at hmajor
  have hinner (d : ℕ) (hd : d ∈ Ioc 0 X) :
      (∑ m ∈ Ioc 0 (X / d), divisorAF m) ≤ (X : ℝ) / d * (1 + Real.log X) := by
    have hd' := mem_Ioc.mp hd
    have hdiv : 0 < X / d := Nat.div_pos hd'.2 hd'.1
    have hdiv0 : (0 : ℝ) < (X / d : ℕ) := by exact_mod_cast hdiv
    have hdiv1 : (1 : ℝ) ≤ (X / d : ℕ) := by exact_mod_cast hdiv
    have hdivX : ((X / d : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X d
    have hlog := Real.log_le_log hdiv0 hdivX
    have hlog0 : 0 ≤ 1 + Real.log ((X / d : ℕ) : ℝ) := by
      linarith [Real.log_nonneg hdiv1]
    calc
      _ ≤ ((X / d : ℕ) : ℝ) * (1 + Real.log ((X / d : ℕ) : ℝ)) := sum_divisorAF_le _
      _ ≤ (X : ℝ) / d * (1 + Real.log X) :=
        mul_le_mul Nat.cast_div_le (by linarith) hlog0 (by positivity)
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, repeatedAF W d * (∑ m ∈ Ioc 0 (X / d), divisorAF m) := hmajor
    _ ≤ ∑ d ∈ Ioc 0 X, repeatedAF W d * ((X : ℝ) / d * (1 + Real.log X)) := by
      exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hinner d hd)
        (repeatedAF_nonneg W hW d))
    _ = ((X : ℝ) * (1 + Real.log X)) *
        (∑ d ∈ Ioc 0 X, repeatedAF W d / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ ((X : ℝ) * (1 + Real.log X)) * Real.exp (9 * C) :=
      mul_le_mul_of_nonneg_left (repeated_reciprocal_prefix_le_exp W hW hC hr0 hr hbound X)
        (mul_nonneg hX0.le hL)
    _ = _ := by ring

theorem profileProduct_fractional_prefix_le (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ) ^ η ≤ 2) (hsmallA : A ^ η ≤ 3 / 2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v)
    {X : ℕ} (hX : 0 < X) :
    (∑ m ∈ Ioc 0 X, (profileProduct G m : ℝ) ^ η) ≤
      Real.exp (9 * C ^ η) * X * (1 + Real.log X) := by
  let W : ℕ → ℝ := fun v => (G v : ℝ) ^ η
  have hW0 : W 0 = 1 := by simp [W, hG0]
  have hW : ∀ v, 0 ≤ W v := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbound (v : ℕ) (hv : 2 ≤ v) : W v ≤ C ^ η * (A ^ η) ^ v := by
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg (G v)) (hgrowth v hv) hη
    rw [Real.mul_rpow hC (pow_nonneg hA _)] at hh
    have hp : (A ^ v) ^ η = (A ^ η) ^ v := by
      rw [← Real.rpow_natCast_mul hA v η, mul_comm (v : ℝ) η,
        Real.rpow_mul_natCast hA η v]
    simpa only [W, hp] using hh
  have hh := profileAF_prefix_le_exp W hW0 hW hG1
    (Real.rpow_nonneg hC η) (Real.rpow_nonneg hA η) hsmallA hbound hX
  unfold realPrefixSum at hh
  convert! hh using 1
  apply sum_congr rfl
  intro m hm
  exact (profileAF_eq_profileProduct_rpow G η (by have := (mem_Ioc.mp hm).1; omega)).symm

end
end LambertDigits.Digits.Foundation.Resonant

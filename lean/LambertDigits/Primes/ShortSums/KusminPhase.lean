import LambertDigits.Primes.ShortSums.KusminTelescoping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First derivative test from monotone phase differences

This step uses no Vinogradov or zero-free assumption. It is intended
for the large summation intervals `N ≥ |t|`, which lie outside the
Vinogradov sum contract.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem norm_exp_I_mul_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖
      ≤ |x - y| := by
  have hid : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- A small positive phase difference remains quantitatively separated from one. -/
theorem half_le_norm_one_sub_exp_I_mul {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    θ / 2 ≤ ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have hsin := Real.mul_le_sin (x := θ / 2) (by positivity)
    (by linarith [Real.pi_gt_three])
  have hcoef : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  have hsnonneg : 0 ≤ Real.sin (θ / 2) :=
    (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (by positivity)).trans hsin
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hsnonneg)]
  have h := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ θ / 2)
  linarith

theorem half_le_norm_one_sub_exp_neg_I_mul {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    θ / 2 ≤ ‖1 - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))‖ := by
  have h := half_le_norm_one_sub_exp_I_mul hθ hθ₁
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one] at h ⊢
  simpa only [neg_div, Real.sin_neg, mul_neg, norm_neg] using h

/-- A quantitative finite form of the first derivative test.
The actual derivative calculation for `t log(n+u)` is connected separately. -/
theorem norm_sum_range_le_of_antitone_phase
    (z : ℕ → ℂ) (θ : ℕ → ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ i ≤ N, ‖z i‖ ≤ 1)
    (hstep : ∀ i < N, z (i + 1) = z i *
      Complex.exp (Complex.I * ((-θ i : ℝ) : ℂ)))
    (hθlo : ∀ i ≤ N, δ ≤ θ i) (hθhi : ∀ i ≤ N, θ i ≤ 1)
    (hmono : ∀ i < N, θ (i + 1) ≤ θ i) :
    ‖∑ i ∈ range N, z i‖ ≤ 4 / δ + 4 * θ 0 / δ ^ (2 : ℕ) := by
  let w : ℕ → ℂ := fun i => Complex.exp (Complex.I * ((-θ i : ℝ) : ℂ))
  have hgap (i : ℕ) (hi : i ≤ N) : δ / 2 ≤ ‖1 - w i‖ := by
    exact (by linarith [hθlo i hi] : δ / 2 ≤ θ i / 2).trans
      (half_le_norm_one_sub_exp_neg_I_mul ((hδ.le).trans (hθlo i hi)) (hθhi i hi))
  have hvariation : (∑ i ∈ range N, ‖w (i + 1) - w i‖) ≤ θ 0 := by
    calc
      (∑ i ∈ range N, ‖w (i + 1) - w i‖)
        ≤ ∑ i ∈ range N, (θ i - θ (i + 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := norm_exp_I_mul_sub_exp_I_mul_le (-θ (i + 1)) (-θ i)
          simpa only [neg_sub_neg, abs_of_nonneg (sub_nonneg.mpr
            (hmono i (Finset.mem_range.mp hi)))] using h
      _ = θ 0 - θ N := Finset.sum_range_sub' θ N
      _ ≤ θ 0 := by linarith [hθlo N le_rfl]
  have h := norm_sum_range_le_of_phase_gap_variation z w N
    (by positivity : 0 < δ / 2) hz hstep hgap hvariation
  convert h using 1 <;> field_simp <;> ring

#print axioms norm_exp_I_mul_sub_exp_I_mul_le
#print axioms norm_sum_range_le_of_antitone_phase

end LambertDigits.Primes.ShortSums

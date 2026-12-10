import LambertDigits.Binary.CircleOrbit

/-!
# Deterministic Fourier error bounds for truncation

Finite product telescoping and the corresponding convergent-series bound
are proved directly for the circle characters. In the arithmetic prefix
estimate the source-dependent proxy-height translation disappears when
the finite window is enlarged to the complete integer orbit.
-/

noncomputable section
open Finset Filter
open scoped Topology BigOperators

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- Unit-circle characters turn a difference into a difference from one. -/
theorem norm_phaseChar_difference (x y : ℝ) :
    ‖phaseChar x - phaseChar y‖ = ‖phaseChar (x - y) - 1‖ := by
  have heq : phaseChar x - phaseChar y =
      (phaseChar (x - y) - 1) * phaseChar y := by
    rw [sub_mul, one_mul, ← phaseChar_add]
    congr 1
    ring
  rw [heq, norm_mul, norm_phaseChar, mul_one]

/-- One step of the product telescoping inequality. -/
theorem norm_phaseChar_add_difference_le (x y u v : ℝ) :
    ‖phaseChar (x + u) - phaseChar (y + v)‖ ≤
      ‖phaseChar x - phaseChar y‖ + ‖phaseChar u - phaseChar v‖ := by
  rw [phaseChar_add, phaseChar_add]
  have heq : phaseChar x * phaseChar u - phaseChar y * phaseChar v =
      (phaseChar x - phaseChar y) * phaseChar u +
        phaseChar y * (phaseChar u - phaseChar v) := by ring
  rw [heq]
  simpa only [norm_mul, norm_phaseChar, mul_one, one_mul] using
    norm_add_le ((phaseChar x - phaseChar y) * phaseChar u)
      (phaseChar y * (phaseChar u - phaseChar v))

/-- Finite telescoping, with the exact sum of individual Fourier errors. -/
theorem norm_phaseChar_sum_difference_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    ‖phaseChar (∑ i ∈ s, x i) - phaseChar (∑ i ∈ s, y i)‖ ≤
      ∑ i ∈ s, ‖phaseChar (x i) - phaseChar (y i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, sum_insert ha]
      exact (norm_phaseChar_add_difference_le _ _ _ _).trans (add_le_add le_rfl ih)

/-- Individual Fourier errors are summable for summable real series. -/
theorem summable_phaseChar_difference {ι : Type*} {x y : ι → ℝ}
    (hx : Summable x) (hy : Summable y) :
    Summable (fun i => ‖phaseChar (x i) - phaseChar (y i)‖) := by
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => norm_phaseChar_sub_le _ _)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hx.sub hy).abs.mul_left (2 * Real.pi)

/-- Infinite telescoping is obtained by taking limits of the finite products. -/
theorem norm_phaseChar_tsum_difference_le {ι : Type*} {x y : ι → ℝ}
    (hx : Summable x) (hy : Summable y) :
    ‖phaseChar (∑' i, x i) - phaseChar (∑' i, y i)‖ ≤
      ∑' i, ‖phaseChar (x i) - phaseChar (y i)‖ := by
  have hl := (((continuous_phaseChar.tendsto _).comp hx.hasSum).sub
    ((continuous_phaseChar.tendsto _).comp hy.hasSum)).norm
  exact le_of_tendsto_of_tendsto hl (summable_phaseChar_difference hx hy).hasSum
    (Eventually.of_forall (fun s => norm_phaseChar_sum_difference_le s x y))

/-- The circle-distance bound, rather than an absolute real jump moment. -/
theorem norm_phaseChar_int_tsum_difference_le_circle {ι : Type*} {x y : ι → ℝ}
    (hx : Summable x) (hy : Summable y) (h : ℤ) :
    ‖phaseChar ((h : ℝ) * ∑' i, x i) - phaseChar ((h : ℝ) * ∑' i, y i)‖ ≤
      (2 * Real.pi * |(h : ℝ)|) * ∑' i, ‖((x i - y i : ℝ) : UnitAddCircle)‖ := by
  have hs : Summable (fun i => ‖((x i - y i : ℝ) : UnitAddCircle)‖) := by
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _)
      (fun i => circle_norm_le_abs _)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hx.sub hy).abs
  calc
    _ ≤ ∑' i, ‖phaseChar ((h : ℝ) * x i) - phaseChar ((h : ℝ) * y i)‖ := by
      simpa only [tsum_mul_left] using
        norm_phaseChar_tsum_difference_le (hx.mul_left (h : ℝ)) (hy.mul_left (h : ℝ))
    _ ≤ ∑' i, (2 * Real.pi * |(h : ℝ)|) * ‖((x i - y i : ℝ) : UnitAddCircle)‖ := by
      apply (summable_phaseChar_difference (hx.mul_left (h : ℝ))
        (hy.mul_left (h : ℝ))).tsum_le_tsum _ (hs.mul_left _)
      intro i
      rw [norm_phaseChar_difference, ← mul_sub]
      exact norm_phaseChar_int_mul_sub_one_le_circle h _
    _ = _ := tsum_mul_left

/-- A finite translated natural window is bounded by the full integer orbit. -/
theorem sum_translated_nat_window_le_tsum (M : Finset ℕ) (H : ℤ)
    {F : ℤ → ℝ} (hF : Summable F) (hF0 : ∀ j, 0 ≤ F j) :
    (∑ m ∈ M, F ((m : ℤ) - H)) ≤ ∑' j : ℤ, F j := by
  classical
  calc
    _ = ∑ j ∈ M.image (fun m : ℕ => (m : ℤ) - H), F j := by
      rw [sum_image]
      intro m hm n hn hmn
      exact_mod_cast (sub_left_injective hmn)
    _ ≤ _ := hF.sum_le_tsum _ (fun j hj => hF0 j)

/-- Prefix Fourier error after exchanging the finite time and source sums.
The entire source-height translation disappears from the upper bound. -/
theorem finite_window_fourier_error_le_orbits {B : ℕ} (hB : 2 ≤ B) (h : ℤ)
    (M s : Finset ℕ) (x y : ℕ → ℝ) (height : ℕ → ℤ) (w : ℕ → ℝ)
    (hxy : ∀ n ∈ s, x n - y n = (B : ℝ) ^ (-height n) * w n)
    (horbit : ∀ n ∈ s, Summable (fun j : ℤ =>
      ‖phaseChar ((h : ℝ) * ((B : ℝ) ^ j * w n)) - 1‖)) :
    (∑ m ∈ M, ‖phaseChar ((h : ℝ) * (B : ℝ)^m * ∑ n ∈ s, x n) -
      phaseChar ((h : ℝ) * (B : ℝ)^m * ∑ n ∈ s, y n)‖) ≤
      ∑ n ∈ s, ∑' j : ℤ, ‖phaseChar ((h : ℝ) * ((B : ℝ)^j * w n)) - 1‖ := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  calc
    _ ≤ ∑ m ∈ M, ∑ n ∈ s,
        ‖phaseChar ((h : ℝ) * (B : ℝ)^m * x n) -
          phaseChar ((h : ℝ) * (B : ℝ)^m * y n)‖ := by
      apply sum_le_sum
      intro m hm
      simpa only [mul_sum] using norm_phaseChar_sum_difference_le s
        (fun n => (h : ℝ) * (B : ℝ)^m * x n)
        (fun n => (h : ℝ) * (B : ℝ)^m * y n)
    _ = ∑ n ∈ s, ∑ m ∈ M,
        ‖phaseChar ((h : ℝ) * ((B : ℝ)^((m : ℤ) - height n) * w n)) - 1‖ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro m hm
      rw [norm_phaseChar_difference, ← mul_sub, hxy n hn]
      congr 2
      rw [zpow_sub₀ hB0, zpow_natCast, zpow_neg]
      ring
    _ ≤ _ := sum_le_sum (fun n hn =>
      sum_translated_nat_window_le_tsum M (height n) (horbit n hn) (fun j => norm_nonneg _))

/-- A deterministic budget for each source gives the complete finite prefix bound. -/
theorem finite_window_fourier_error_le_budget {B : ℕ} (hB : 2 ≤ B) (h : ℤ)
    (M s : Finset ℕ) (x y : ℕ → ℝ) (height : ℕ → ℤ) (w budget : ℕ → ℝ)
    (hxy : ∀ n ∈ s, x n - y n = (B : ℝ) ^ (-height n) * w n)
    (horbit : ∀ n ∈ s, Summable (fun j : ℤ =>
      ‖phaseChar ((h : ℝ) * ((B : ℝ)^j * w n)) - 1‖))
    (hbudget : ∀ n ∈ s,
      (∑' j : ℤ, ‖phaseChar ((h : ℝ) * ((B : ℝ)^j * w n)) - 1‖) ≤ budget n) :
    (∑ m ∈ M, ‖phaseChar ((h : ℝ) * (B : ℝ)^m * ∑ n ∈ s, x n) -
      phaseChar ((h : ℝ) * (B : ℝ)^m * ∑ n ∈ s, y n)‖) ≤
      ∑ n ∈ s, budget n :=
  (finite_window_fourier_error_le_orbits hB h M s x y height w hxy horbit).trans
    (sum_le_sum hbudget)

#print axioms norm_phaseChar_sum_difference_le
#print axioms norm_phaseChar_tsum_difference_le
#print axioms norm_phaseChar_int_tsum_difference_le_circle
#print axioms finite_window_fourier_error_le_orbits
#print axioms finite_window_fourier_error_le_budget

end LambertDigits.Binary

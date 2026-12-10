import LambertDigits.Probability.WindowCharacteristic
import LambertDigits.Probability.EndpointProduct

/-!
# The explicit finite Poisson window error

The stopped endpoint product is applied to the actual conditional
hit rates. Every constant is independent of the Fourier parameters
and of the reading field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- Truncated sums are paid for by the sum of truncated terms. -/
theorem min_one_sum_le {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, 0 ≤ f i) :
    min 1 (∑ i ∈ T, f i) ≤ ∑ i ∈ T, min 1 (f i) := by
  by_cases hb : ∃ i ∈ T, 1 ≤ f i
  · obtain ⟨i, hi, hfi⟩ := hb
    have hs := Finset.single_le_sum (f := fun j => min 1 (f j))
      (fun j hj => le_min zero_le_one (hf j hj)) hi
    rw [min_eq_left hfi] at hs
    exact (min_le_left _ _).trans hs
  · have hall (i : ι) (hi : i ∈ T) : f i ≤ 1 :=
      le_of_lt (lt_of_not_ge (fun h => hb ⟨i, hi, h⟩))
    have he : (∑ i ∈ T, min 1 (f i)) = ∑ i ∈ T, f i :=
      Finset.sum_congr rfl (fun i hi => min_eq_right (hall i hi))
    rw [he]
    exact min_le_right _ _

theorem min_one_add_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + b := by
  by_cases ha : a ≤ 1
  · rw [min_eq_right ha]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge ha)]
    exact (min_le_left _ _).trans (by linarith)

theorem min_one_mul_le {c : ℝ} (hc : 1 ≤ c) (a : ℝ) :
    min 1 (c * a) ≤ c * min 1 a := by
  by_cases ha : a ≤ 1
  · rw [min_eq_right ha]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge ha), mul_one]
    exact (min_le_left _ _).trans hc

/-- A fixed endpoint budget exceeding the target sum when individual discrepancies are ≤1. -/
def windowK0 (r : ℕ) (L : ℝ) : ℝ := 2 * (r : ℝ) * (L + 1) + 1

/-- The explicit constant in the finite window error, uniform in θ. -/
def windowConstant (r : ℕ) (L : ℝ) : ℝ :=
  2 * Real.exp (3 * windowK0 r L + 2 * (r : ℝ) * L) * (2 + 4 * (r : ℝ)) +
    (1 + Real.exp (2 * windowK0 r L + 2 * (r : ℝ) * L)) * (1 + 16 * (r : ℝ))

theorem window_k0_ge_one (r : ℕ) {L : ℝ} (hL : 0 ≤ L) : 1 ≤ windowK0 r L := by
  unfold windowK0
  have h := mul_nonneg (by positivity : 0 ≤ 2 * (r : ℝ)) (by linarith : 0 ≤ L + 1)
  linarith

theorem window_constant_pos (r : ℕ) (L : ℝ) : 0 < windowConstant r L := by
  unfold windowConstant
  positivity

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The pathwise capped compensator error of an ordered window. -/
def windowDeviation {r : ℕ} (s : S) (w : Fin r → Fin J)
    (lam : S → Fin J → ℝ) (x : path J k) : ℝ :=
  ∑ j, min 1 |F.Lambda s x (w j) - lam s (w j)|

/-- The pathwise square sum of conditional rates in the window. -/
def windowSquares {r : ℕ} (s : S) (w : Fin r → Fin J) (x : path J k) : ℝ :=
  ∑ j, ∑ i, (F.p s i x (w j)) ^ 2

theorem window_deviation_nonneg {r : ℕ} (s : S) (w : Fin r → Fin J)
    (lam : S → Fin J → ℝ) (x : path J k) : 0 ≤ F.windowDeviation s w lam x :=
  Finset.sum_nonneg fun j _ => le_min zero_le_one (abs_nonneg _)

theorem window_squares_nonneg {r : ℕ} (s : S) (w : Fin r → Fin J)
    (x : path J k) : 0 ≤ F.windowSquares s w x :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Addition of the actual predictable increments yields the actual compensators. -/
theorem window_alpha_sum {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (x : path J k) :
    (∑ i, F.windowAlpha s w theta i x) =
      ∑ j, windowCoeff theta j * (F.Lambda s x (w j) : ℂ) := by
  unfold windowAlpha Lambda
  rw [Finset.sum_comm]
  simp only [Complex.ofReal_sum, Finset.mul_sum]

/-- The sum of increment norms is controlled before any stopping. -/
theorem window_alpha_norm_sum_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (x : path J k) :
    (∑ i, ‖F.windowAlpha s w theta i x‖) ≤
      2 * ∑ j, F.Lambda s x (w j) := by
  calc
    _ ≤ ∑ i, 2 * ∑ j, F.p s i x (w j) :=
      Finset.sum_le_sum fun i _ => F.window_alpha_norm_le s w theta i x
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rfl

/-- The square error is controlled by the original conditional square sum. -/
theorem window_alpha_square_sum_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (x : path J k) :
    (∑ i, ‖F.windowAlpha s w theta i x‖ ^ 2) ≤
      4 * (r : ℝ) * F.windowSquares s w x := by
  calc
    _ ≤ ∑ i, 4 * (r : ℝ) * ∑ j, (F.p s i x (w j)) ^ 2 :=
      Finset.sum_le_sum fun i _ => F.window_alpha_norm_square_le s w theta i x
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      rfl

/-- The target exponent is bounded independently of the Fourier parameters. -/
theorem window_exponent_norm_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (lam : S → Fin J → ℝ) {L : ℝ}
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) :
    ‖F.windowExponent s w lam theta‖ ≤ 2 * (r : ℝ) * L := by
  calc
    _ ≤ ∑ j, ‖(lam s (w j) : ℂ) * windowCoeff theta j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin r, 2 * L := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 s (w j))]
      calc
        _ ≤ lam s (w j) * 2 :=
          mul_le_mul_of_nonneg_left (window_coeff_norm_le theta j) (hlam0 s (w j))
        _ ≤ 2 * L := by linarith [hlamL s (w j)]
    _ = _ := by simp; ring

/-- Compensator discrepancy controls the endpoint exponent discrepancy. -/
theorem window_alpha_deviation_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (lam : S → Fin J → ℝ) (x : path J k) :
    ‖(∑ i, F.windowAlpha s w theta i x) - F.windowExponent s w lam theta‖ ≤
      2 * ∑ j, |F.Lambda s x (w j) - lam s (w j)| := by
  have he : (∑ i, F.windowAlpha s w theta i x) - F.windowExponent s w lam theta =
      ∑ j, windowCoeff theta j * ((F.Lambda s x (w j) - lam s (w j) : ℝ) : ℂ) := by
    rw [F.window_alpha_sum]
    unfold windowExponent
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ∑ j, ‖windowCoeff theta j * ((F.Lambda s x (w j) - lam s (w j) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, 2 * |F.Lambda s x (w j) - lam s (w j)| := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (window_coeff_norm_le theta j) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Pointwise epsilon input for F6, with no good-event restriction. -/
theorem window_endpoint_epsilon_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (lam : S → Fin J → ℝ) (x : path J k) :
    min 1 (endpointEpsilon (F.windowAlpha s w theta) (F.windowExponent s w lam theta) x) ≤
      2 * F.windowDeviation s w lam x + 4 * (r : ℝ) * F.windowSquares s w x := by
  have hsum := min_one_sum_le (univ : Finset (Fin r))
    (fun j => |F.Lambda s x (w j) - lam s (w j)|) (fun j _ => abs_nonneg _)
  unfold endpointEpsilon
  calc
    _ ≤ min 1 ‖(∑ i, F.windowAlpha s w theta i x) - F.windowExponent s w lam theta‖ +
        ∑ i, ‖F.windowAlpha s w theta i x‖ ^ 2 :=
      min_one_add_le _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ ≤ min 1 (2 * ∑ j, |F.Lambda s x (w j) - lam s (w j)|) +
        4 * (r : ℝ) * F.windowSquares s w x :=
      add_le_add (min_le_min_left 1 (F.window_alpha_deviation_le s w theta lam x))
        (F.window_alpha_square_sum_le s w theta x)
    _ ≤ 2 * F.windowDeviation s w lam x +
        4 * (r : ℝ) * F.windowSquares s w x := by
      apply add_le_add _ le_rfl
      exact (min_one_mul_le (by norm_num : (1 : ℝ) ≤ 2) _).trans
        (mul_le_mul_of_nonneg_left hsum (by norm_num))

/-- If the endpoint budget is exceeded, a capped compensator deviation or a
large conditional rate must already pay for the bad event. -/
theorem window_endpoint_bad_le {r : ℕ} (s : S) (w : Fin r → Fin J)
    (theta : Fin r → ℝ) (lam : S → Fin J → ℝ) {L : ℝ}
    (hlamL : ∀ s a, lam s a ≤ L) (x : path J k) :
    (if endpointGood (windowK0 r L) (F.windowAlpha s w theta) x then (0 : ℝ) else 1) ≤
      F.windowDeviation s w lam x + 16 * (r : ℝ) * F.windowSquares s w x := by
  have hu0 := F.window_deviation_nonneg s w lam x
  have hv0 := F.window_squares_nonneg s w x
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  by_cases hg : endpointGood (windowK0 r L) (F.windowAlpha s w theta) x
  · simp only [hg, if_true]
    exact add_nonneg hu0 (mul_nonneg (by positivity) hv0)
  simp only [hg, if_false]
  by_cases hu : 1 ≤ F.windowDeviation s w lam x
  · exact hu.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hv0))
  have hd (j : Fin r) : |F.Lambda s x (w j) - lam s (w j)| ≤ 1 := by
    have hs : min 1 |F.Lambda s x (w j) - lam s (w j)| ≤
        F.windowDeviation s w lam x :=
      Finset.single_le_sum (f := fun j => min 1 |F.Lambda s x (w j) - lam s (w j)|)
        (fun j _ => le_min zero_le_one (abs_nonneg _)) (Finset.mem_univ j)
    by_contra hn
    rw [min_eq_left (le_of_not_ge hn)] at hs
    exact hu hs
  have hLambda (j : Fin r) : F.Lambda s x (w j) ≤ L + 1 := by
    have h := le_abs_self (F.Lambda s x (w j) - lam s (w j))
    have hl := hlamL s (w j)
    linarith [hd j]
  have hsum : (∑ i, ‖F.windowAlpha s w theta i x‖) ≤ windowK0 r L := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => hLambda j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have ha := F.window_alpha_norm_sum_le s w theta x
    unfold windowK0
    linarith
  have hmax : ¬ ∀ i, ‖F.windowAlpha s w theta i x‖ ≤ 1 / 2 := fun hh => hg ⟨hh, hsum⟩
  obtain ⟨i, hi⟩ := not_forall.mp hmax
  have hi' : 1 / 2 < ‖F.windowAlpha s w theta i x‖ := lt_of_not_ge hi
  have hsingle : ‖F.windowAlpha s w theta i x‖ ^ 2 ≤
      ∑ j, ‖F.windowAlpha s w theta j x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖F.windowAlpha s w theta j x‖ ^ 2)
      (fun j _ => sq_nonneg ‖F.windowAlpha s w theta j x‖) (Finset.mem_univ i)
  have hq := F.window_alpha_square_sum_le s w theta x
  nlinarith [sq_nonneg (‖F.windowAlpha s w theta i x‖ - 1 / 2)]

end ReadField
end LambertDigits.Probability

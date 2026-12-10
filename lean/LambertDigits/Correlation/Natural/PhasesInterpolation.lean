import LambertDigits.Correlation.Natural.FrequencyAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Normalized finite frequency interpolation

The algebra holds for every finite summation set and arbitrary coefficients
in the unit disk. The remainder is then controlled solely by one moment
of the nonnegative phase exponent.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- Finite interpolation with a remainder of order k.
Factor 2^k depends only on the order fixed beforehand. -/
theorem norm_sum_le_of_interpolation {ι : Type*} (S : Finset ι)
    (a z : ι → ℂ) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (hTw : ∀ j : ℕ, j < k → ‖∑ n ∈ S, a n * (z n) ^ (j + 1)‖ ≤ B) :
    ‖∑ n ∈ S, a n‖ ≤ (2 : ℝ) ^ k * B + ∑ n ∈ S, ‖1 - z n‖ ^ k := by
  let c : ℕ → ℂ := fun j => (-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)
  have hpoint (n : ι) :
      a n = (∑ j ∈ range k, c j * (a n * (z n) ^ (j + 1))) +
        a n * (1 - z n) ^ k := by
    calc
      a n = a n * 1 := (mul_one _).symm
      _ = a n * ((∑ j ∈ range k, c j * (z n) ^ (j + 1)) +
          (1 - z n) ^ k) := by rw [binomial_interpolation]
      _ = _ := by
        rw [mul_add, mul_sum]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
  have heq : (∑ n ∈ S, a n) =
      (∑ j ∈ range k, c j * (∑ n ∈ S, a n * (z n) ^ (j + 1))) +
        ∑ n ∈ S, a n * (1 - z n) ^ k := by
    calc
      _ = ∑ n ∈ S, ((∑ j ∈ range k, c j * (a n * (z n) ^ (j + 1))) +
          a n * (1 - z n) ^ k) := sum_congr rfl (fun n _ => hpoint n)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp only [mul_sum]
  have hfirst : ‖∑ j ∈ range k, c j * (∑ n ∈ S, a n * (z n) ^ (j + 1))‖ ≤
      (2 : ℝ) ^ k * B := by
    calc
      _ ≤ ∑ j ∈ range k, ‖c j * (∑ n ∈ S, a n * (z n) ^ (j + 1))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ range k, ‖c j‖ * B := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hTw j (mem_range.mp hj)) (norm_nonneg _)
      _ = (∑ j ∈ range k, ‖c j‖) * B := (sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ k * B :=
        mul_le_mul_of_nonneg_right (sum_interpolation_coeff_norm_le k) hB
  have hrest : ‖∑ n ∈ S, a n * (1 - z n) ^ k‖ ≤
      ∑ n ∈ S, ‖1 - z n‖ ^ k := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (ha n hn)
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hfirst hrest)

/-- The global Lipschitz bound for the circle phase; no smallness of v is needed. -/
theorem norm_one_sub_ePhase_le (v : ℝ) :
    ‖1 - LambertDigits.Collision.ePhase v‖ ≤ 2 * Real.pi * |v| := by
  calc
    _ = ‖Complex.exp (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)) - 1‖ := by
      rw [norm_sub_rev]
      unfold LambertDigits.Collision.ePhase
      rw [mul_comm]
    _ ≤ ‖2 * Real.pi * v‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |v| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- The entire interpolation remainder is controlled by one ordinary
moment; the exponent needs no additive or multiplicative structure. -/
theorem sum_phase_rest_le {ι : Type*} (S : Finset ι)
    (E : ι → ℕ) (t : ℝ) (k : ℕ) :
    (∑ n ∈ S, ‖1 - LambertDigits.Collision.ePhase (t * (E n : ℝ))‖ ^ k) ≤
      (2 * Real.pi * |t|) ^ k * ∑ n ∈ S, (E n : ℝ) ^ k := by
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  have hn : ‖1 - LambertDigits.Collision.ePhase (t * (E n : ℝ))‖ ≤
      (2 * Real.pi * |t|) * (E n : ℝ) := by
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (E n) : (0 : ℝ) ≤ E n),
      mul_assoc] using norm_one_sub_ePhase_le (t * (E n : ℝ))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn k

/-- Natural-number powers of the phase are frequency multiplications. -/
theorem ePhase_nat_mul (j : ℕ) (v : ℝ) :
    LambertDigits.Collision.ePhase ((j : ℝ) * v) = LambertDigits.Collision.ePhase v ^ j := by
  unfold LambertDigits.Collision.ePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The usable form: finitely many outward-shifted frequencies plus
one moment control the original sum. -/
theorem norm_sum_le_of_phase_interpolation {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (E : ι → ℕ) (t : ℝ) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (hTw : ∀ j : ℕ, j < k →
      ‖∑ n ∈ S, a n * LambertDigits.Collision.ePhase (((j + 1 : ℕ) : ℝ) *
        (t * (E n : ℝ)))‖ ≤ B) :
    ‖∑ n ∈ S, a n‖ ≤ (2 : ℝ) ^ k * B +
      (2 * Real.pi * |t|) ^ k * ∑ n ∈ S, (E n : ℝ) ^ k := by
  have hh := norm_sum_le_of_interpolation S a
    (fun n => LambertDigits.Collision.ePhase (t * (E n : ℝ))) k B hB ha
    (by simpa only [ePhase_nat_mul] using hTw)
  exact hh.trans (add_le_add le_rfl (sum_phase_rest_le S E t k))

#print axioms norm_sum_le_of_interpolation
#print axioms norm_one_sub_ePhase_le
#print axioms sum_phase_rest_le
#print axioms ePhase_nat_mul
#print axioms norm_sum_le_of_phase_interpolation

end LambertDigits.Correlation.Natural

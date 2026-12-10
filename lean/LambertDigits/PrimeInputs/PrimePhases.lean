import LambertDigits.Collision.Foundations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The elementary phase lower bound for the small-height case

The lower bound applies in the third prime-distance case.
The bounds hold for the original real frequency, without a silent
choice of a representative modulo one.
-/

noncomputable section

namespace LambertDigits.PrimeInputs

/-- Jordan gives the quantitative quadratic distance lower bound
on the symmetric fundamental interval. -/
theorem eight_mul_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    8 * θ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * θ) := by
  have harg : |2 * Real.pi * θ| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have h := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith
  have h := Real.cos_le_one_sub_mul_cos_sq harg
  have heq : 2 / Real.pi ^ 2 * (2 * Real.pi * θ) ^ 2 = 8 * θ ^ 2 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [heq] at h
  linarith

/-- Distance from every integer suffices; no extra assumption on
a selected representative is introduced. -/
theorem phase_cos_lower {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ θ) :
    8 * δ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * θ) := by
  let k : ℤ := round θ
  have hsmall : |θ - (k : ℝ)| ≤ 1 / 2 := abs_sub_round θ
  have hdist : δ ≤ |θ - (k : ℝ)| := hgap k
  have hsq : δ ^ 2 ≤ (θ - (k : ℝ)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ hdist 2
  have hbase := eight_mul_sq_le_one_sub_cos hsmall
  have hperiod : Real.cos (2 * Real.pi * (θ - (k : ℝ))) =
      Real.cos (2 * Real.pi * θ) := by
    convert Real.cos_sub_int_mul_two_pi (2 * Real.pi * θ) k using 1 <;> congr 1 <;> ring
  rw [hperiod] at hbase
  nlinarith

/-- Cosine is 1-Lipschitz; the prime phase `t log p` costs at most
its absolute value. -/
theorem phase_cos_perturbation {δ θ v : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ θ) :
    8 * δ ^ 2 - |v| ≤ 1 - Real.cos (2 * Real.pi * θ + v) := by
  have hbase := phase_cos_lower hδ hgap
  have hdiff := Real.abs_cos_sub_cos_le (2 * Real.pi * θ + v) (2 * Real.pi * θ)
  rw [add_sub_cancel_left] at hdiff
  have hupper := (abs_le.mp hdiff).2
  linarith

/-- The absorbed form of the small-height case, with absolute constant 4. -/
theorem phase_cos_perturbation_lower {δ θ v : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ θ) (hv : |v| ≤ 4 * δ ^ 2) :
    4 * δ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * θ + v) := by
  have h := phase_cos_perturbation (v := v) hδ hgap
  linarith

/-- The real part of the complex phase actually used. -/
theorem ePhase_mul_exp_re (θ v : ℝ) :
    (LambertDigits.Collision.ePhase θ * Complex.exp ((v : ℂ) * Complex.I)).re =
      Real.cos (2 * Real.pi * θ + v) := by
  rw [LambertDigits.Collision.ePhase, ← Complex.exp_add]
  have heq : ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I +
      (v : ℂ) * Complex.I = ((2 * Real.pi * θ + v : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

/-- Small heights in the complex representation, immediately before
dividing by the prime and summing. -/
theorem phase_re_perturbation_lower {δ θ v : ℝ} (hδ : 0 ≤ δ)
    (hgap : LambertDigits.Collision.distanceOfIntegers δ θ) (hv : |v| ≤ 4 * δ ^ 2) :
    4 * δ ^ 2 ≤
      1 - (LambertDigits.Collision.ePhase θ * Complex.exp ((v : ℂ) * Complex.I)).re := by
  rw [ePhase_mul_exp_re]
  exact phase_cos_perturbation_lower hδ hgap hv

#print axioms phase_cos_lower
#print axioms phase_re_perturbation_lower

end LambertDigits.PrimeInputs

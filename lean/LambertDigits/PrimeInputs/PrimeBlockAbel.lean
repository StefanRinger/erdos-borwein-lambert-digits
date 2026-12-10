import LambertDigits.PrimeInputs.Foundations
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial summation for the actual prime block

The order of limit parameters remains visible. The identity works
with the actual real interval endpoints, not with a modified sum.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

@[simp] theorem prime_log_coeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    primeLogCoeff χ 0 = 0 := by simp [primeLogCoeff]

@[simp] theorem prime_log_coeff_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    primeLogCoeff χ 1 = 0 := by simp [primeLogCoeff]

theorem prime_log_sum_eq_prime_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    primeLogSum χ x =
      ∑ p ∈ (⌊x⌋₊).primesLE, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) := by
  simp only [primeLogSum, primeLogCoeff, Nat.primesLE_eq_filter_Icc_zero, sum_filter]

theorem prime_block_sum_eq_sum_ioc {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    primeBlockSum χ t a b =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, primeAbelWeight t n * primeLogCoeff χ n := by
  have hsets : (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ)) =
      (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, Nat.floor_lt ha]
    tauto
  rw [primeBlockSum, hsets, sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · have hlog : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt)))
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [hp, if_pos, primeLogCoeff]
    dsimp [primeAbelWeight, archPhase]
    field_simp [hlog, hn0]
  · simp [primeLogCoeff, hp]

/-- The derivative of the partial-summation weight in factored form. -/
theorem has_deriv_at_prime_abel_weight (t : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (primeAbelWeight t)
      (primeAbelWeight t x *
        (((t : ℂ) * Complex.I - 1 - (Real.log x : ℂ)⁻¹) / (x : ℂ))) x := by
  have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hlc : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hx).ne'
  have he := ((((Real.hasDerivAt_log hx0).const_mul t).ofReal_comp).mul_const
    Complex.I).cexp
  have hd := ((hasDerivAt_id x).ofReal_comp).mul ((Real.hasDerivAt_log hx0).ofReal_comp)
  refine (he.div hd (mul_ne_zero hxc hlc)).congr_deriv ?_
  dsimp [primeAbelWeight]
  push_cast
  field_simp [hxc, hlc]
  <;> ring

@[simp] theorem norm_prime_abel_weight (t : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖primeAbelWeight t x‖ = 1 / (x * Real.log x) := by
  simp only [primeAbelWeight, norm_div, Complex.norm_exp_ofReal_mul_I,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one hx), abs_of_pos (Real.log_pos hx)]

/-- The elementary derivative bound used in the paper. -/
theorem norm_deriv_prime_abel_weight_le (t : ℝ) {x : ℝ}
    (hx : 1 < x) (hlog : 1 ≤ Real.log x) :
    ‖deriv (primeAbelWeight t) x‖ ≤ (|t| + 2) / (x ^ 2 * Real.log x) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hl0 : 0 < Real.log x := Real.log_pos hx
  have hinv : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
  have hnum : ‖(t : ℂ) * Complex.I - 1 - (Real.log x : ℂ)⁻¹‖ ≤ |t| + 2 := by
    calc
      _ ≤ ‖(t : ℂ) * Complex.I - 1‖ + ‖(Real.log x : ℂ)⁻¹‖ := norm_sub_le _ _
      _ ≤ (‖(t : ℂ) * Complex.I‖ + ‖(1 : ℂ)‖) + ‖(Real.log x : ℂ)⁻¹‖ :=
        by gcongr; exact norm_sub_le _ _
      _ = |t| + 1 + (Real.log x)⁻¹ := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
      _ ≤ _ := by linarith
  rw [(has_deriv_at_prime_abel_weight t hx).deriv, norm_mul,
    norm_prime_abel_weight t hx, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx0]
  calc
    _ ≤ (1 / (x * Real.log x)) * ((|t| + 2) / x) := by
      gcongr
    _ = _ := by ring

/-- The analytic weight has an integrable derivative on each compact
interval above one. -/
theorem integrable_on_deriv_prime_abel_weight (t : ℝ) {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (deriv (primeAbelWeight t)) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ => primeAbelWeight t x *
      (((t : ℂ) * Complex.I - 1 - (Real.log x : ℂ)⁻¹) / (x : ℂ))) (Set.Icc a b) := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx1).ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have hlc : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
    have hw := (has_deriv_at_prime_abel_weight t hx1).continuousAt
    have hl := Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0)
    apply ContinuousAt.continuousWithinAt
    exact hw.mul ((continuousAt_const.sub (hl.inv₀ hlc)).div
      Complex.continuous_ofReal.continuousAt hxc)
  have heq : Set.EqOn (deriv (primeAbelWeight t))
      (fun x : ℝ => primeAbelWeight t x *
        (((t : ℂ) * Complex.I - 1 - (Real.log x : ℂ)⁻¹) / (x : ℂ)))
      (Set.Icc a b) := by
    intro x hx
    exact (has_deriv_at_prime_abel_weight t (lt_of_lt_of_le ha hx.1)).deriv
  exact (hcont.congr (fun x hx => heq hx)).integrableOn_Icc

/-- Abel's formula, already specialized to the reciprocal-prime sum (3.59).
Differentiability and integrability are standard weight assumptions;
the subsequent weight analysis discharges them. -/
theorem prime_block_sum_abel {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ (primeAbelWeight t) y)
    (hi : IntegrableOn (deriv (primeAbelWeight t)) (Set.Icc a b)) :
    primeBlockSum χ t a b =
      primeAbelWeight t b * primeLogSum χ b -
      primeAbelWeight t a * primeLogSum χ a -
      ∫ y in Set.Ioc a b, deriv (primeAbelWeight t) y * primeLogSum χ y := by
  rw [prime_block_sum_eq_sum_ioc χ t ha]
  exact sum_mul_eq_sub_sub_integral_mul (primeLogCoeff χ) ha hab hd hi

/-- The complete partial-summation identity above one, with differentiability
and integrability assumptions discharged. -/
theorem prime_block_sum_abel_of_one_lt {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    primeBlockSum χ t a b =
      primeAbelWeight t b * primeLogSum χ b -
      primeAbelWeight t a * primeLogSum χ a -
      ∫ y in Set.Ioc a b, deriv (primeAbelWeight t) y * primeLogSum χ y := by
  exact prime_block_sum_abel χ t (le_of_lt (lt_trans zero_lt_one ha)) hab
    (fun y hy => (has_deriv_at_prime_abel_weight t (lt_of_lt_of_le ha hy.1)).differentiableAt)
    (integrable_on_deriv_prime_abel_weight t ha)

end LambertDigits.PrimeInputs

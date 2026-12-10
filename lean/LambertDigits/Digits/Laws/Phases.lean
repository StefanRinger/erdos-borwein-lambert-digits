import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary circle characters

Grid vanishing follows directly from the finite geometric sum.
-/

open Finset

namespace LambertDigits.Digits.Laws

noncomputable def phaseChar (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] theorem norm_phaseChar (x : ℝ) : ‖phaseChar x‖ = 1 := by
  simp [phaseChar, Complex.norm_exp]

theorem phaseChar_ne_zero (x : ℝ) : phaseChar x ≠ 0 := Complex.exp_ne_zero _

theorem continuous_phaseChar : Continuous phaseChar := by
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

@[simp] theorem phaseChar_zero : phaseChar 0 = 1 := by simp [phaseChar]

theorem phaseChar_add (x y : ℝ) : phaseChar (x + y) = phaseChar x * phaseChar y := by
  simp only [phaseChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phaseChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phaseChar (∑ i ∈ s, f i) = ∏ i ∈ s, phaseChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, phaseChar_add, ih]

@[simp] theorem phaseChar_intCast (z : ℤ) : phaseChar (z : ℝ) = 1 := by
  unfold phaseChar
  convert Complex.exp_int_mul_two_pi_mul_I z using 1
  congr 1
  push_cast
  ring

theorem phaseChar_add_intCast (x : ℝ) (z : ℤ) : phaseChar (x + z) = phaseChar x := by
  rw [phaseChar_add, phaseChar_intCast, mul_one]

theorem phaseChar_int_mul_fract (h : ℤ) (y : ℝ) :
    phaseChar ((h : ℝ) * Int.fract y) = phaseChar ((h : ℝ) * y) := by
  have he : (h : ℝ) * y = (h : ℝ) * Int.fract y + ((h * ⌊y⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [he, phaseChar_add_intCast]

theorem phaseChar_eq_one_iff (x : ℝ) : phaseChar x = 1 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro hx
    have hre : Real.cos (2 * Real.pi * x) = 1 := by
      have hh := congrArg Complex.re hx
      simpa [phaseChar, Complex.exp_re] using hh
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre
    refine ⟨n, ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    simpa only [mul_comm] using hn.symm
  · rintro ⟨n, rfl⟩
    exact phaseChar_intCast n

theorem phaseChar_ne_one_of_abs_lt_one {x : ℝ} (hx : x ≠ 0) (hsmall : |x| < 1) :
    phaseChar x ≠ 1 := by
  intro h
  obtain ⟨n, rfl⟩ := (phaseChar_eq_one_iff x).mp h
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hx
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  linarith

theorem phaseChar_nat_mul (n : ℕ) (x : ℝ) : phaseChar ((n : ℝ) * x) = phaseChar x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_add, add_mul, phaseChar_add, ih, pow_succ]

theorem sum_phaseChar_grid_eq_zero {F : ℕ} (hF : 0 < F) {h : ℤ}
    (hh : h ≠ 0) (hsmall : h.natAbs < F) :
    (∑ v ∈ range F, phaseChar ((h : ℝ) * (v : ℝ) / F)) = 0 := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have habs : |(h : ℝ)| < (F : ℝ) := by
    have hc : (h.natAbs : ℝ) < (F : ℝ) := by exact_mod_cast hsmall
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
  have hz : phaseChar ((h : ℝ) / F) ≠ 1 :=
    phaseChar_ne_one_of_abs_lt_one (div_ne_zero hhR hFR.ne') (by
      rw [abs_div, abs_of_pos hFR, div_lt_one hFR]
      exact habs)
  have hp : phaseChar ((h : ℝ) / F) ^ F = 1 := by
    rw [← phaseChar_nat_mul]
    have heq : (F : ℝ) * ((h : ℝ) / F) = h := by field_simp [hFR.ne']
    rw [heq, phaseChar_intCast]
  calc
    _ = ∑ v ∈ range F, phaseChar ((h : ℝ) / F) ^ v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← phaseChar_nat_mul]
      congr 1
      ring
    _ = 0 := by rw [geom_sum_eq hz, hp, sub_self, zero_div]

theorem norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hnorm, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

theorem norm_phaseChar_sub_le (x y : ℝ) :
    ‖phaseChar x - phaseChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have h := norm_exp_I_sub_exp_I_le (2 * Real.pi * x) (2 * Real.pi * y)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  exact h

end LambertDigits.Digits.Laws

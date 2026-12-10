import LambertDigits.Digits.Laws.Assumptions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform lower bounds for the finite Poisson products

The absolute value of each individual finite product is always positive,
but this does not suffice for the limit `R → ∞`. Here a uniform lower
bound is established from a first mark moment; R remains fixed during
the arithmetic limit.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

@[simp] theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  simp [expI, Complex.norm_exp]

@[simp] theorem expI_zero : expI 0 = 1 := by simp [expI]

theorem expI_two_pi (x : ℝ) :
    expI (2 * Real.pi * x) = phaseChar x := by
  simp [expI, phaseChar, mul_comm]

theorem norm_expI_sub_one_le (θ : ℝ) : ‖expI θ - 1‖ ≤ |θ| := by
  simpa [expI, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))

@[simp] theorem norm_testMinus (R : ℕ) (θ : Fin R → ℝ) (m : ℕ) :
    ‖testMinus R θ m‖ = 1 := norm_expI _

@[simp] theorem norm_testTau (R : ℕ) (θ : Fin R → OddResidue R → ℝ) (m : ℕ) :
    ‖testTau R θ m‖ = 1 := norm_expI _

/-- The geometric column factor is at most one, including `R=0`. -/
theorem sum_binary_weights (R : ℕ) :
    (∑ j : Fin R, (1 : ℝ) / 2 ^ (j.val + 1)) = 1 - 1 / 2 ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have hp : (2 : ℝ) ^ R ≠ 0 := by positivity
      field_simp
      ring

theorem sum_binary_weights_le_one (R : ℕ) :
    (∑ j : Fin R, (1 : ℝ) / 2 ^ (j.val + 1)) ≤ 1 := by
  rw [sum_binary_weights]
  exact sub_le_self _ (by positivity)

def thetaMinus (R : ℕ) (k : ℤ) (j : Fin R) : ℝ :=
  2 * Real.pi * (k : ℝ) / 2 ^ (j.val + 1)

def thetaTau (R : ℕ) (k : ℤ) (j : Fin R) (γ : OddResidue R) : ℝ :=
  2 * Real.pi * (k : ℝ) * (γ.val.val : ℝ) / 2 ^ (j.val + 1)

/-- The absolute value of an exponential is bounded below by its exponent norm. -/
theorem exp_neg_norm_le_norm_exp (z : ℂ) :
    Real.exp (-‖z‖) ≤ ‖Complex.exp z‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h := Complex.abs_re_le_norm z
  exact (abs_le.mp h).1

/-- Abstract finite weighted exponent estimate, with a uniform first moment. -/
theorem norm_poisson_exponent_le {ι : Type*} [Fintype ι]
    (R : ℕ) (k : ℤ) (w lam : ι → ℝ) {C : ℝ}
    (hw : ∀ u, 0 ≤ w u) (hlam : ∀ u, 0 ≤ lam u)
    (hC : 0 ≤ C) (hmoment : ∑ u, lam u * w u ≤ C) :
    ‖∑ j : Fin R, ∑ u : ι,
      (lam u : ℂ) * (expI (2 * Real.pi * (k : ℝ) * w u /
        2 ^ (j.val + 1)) - 1)‖ ≤ 2 * Real.pi * |(k : ℝ)| * C := by
  have hterm (j : Fin R) (u : ι) :
      ‖(lam u : ℂ) * (expI (2 * Real.pi * (k : ℝ) * w u /
        2 ^ (j.val + 1)) - 1)‖ ≤
        (2 * Real.pi * |(k : ℝ)| / 2 ^ (j.val + 1)) * (lam u * w u) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam u)]
    calc
      _ ≤ lam u * |2 * Real.pi * (k : ℝ) * w u / 2 ^ (j.val + 1)| :=
        mul_le_mul_of_nonneg_left (norm_expI_sub_one_le _) (hlam u)
      _ = _ := by
        rw [abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (hw u),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (j.val + 1))]
        ring
  calc
    _ ≤ ∑ j : Fin R, ‖∑ u : ι,
        (lam u : ℂ) * (expI (2 * Real.pi * (k : ℝ) * w u /
          2 ^ (j.val + 1)) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin R, ∑ u : ι,
        ‖(lam u : ℂ) * (expI (2 * Real.pi * (k : ℝ) * w u /
          2 ^ (j.val + 1)) - 1)‖ := by
      apply sum_le_sum
      intro j _
      exact norm_sum_le _ _
    _ ≤ ∑ j : Fin R, ∑ u : ι,
        (2 * Real.pi * |(k : ℝ)| / 2 ^ (j.val + 1)) * (lam u * w u) := by
      apply sum_le_sum
      intro j _
      exact sum_le_sum (fun u _ => hterm j u)
    _ = ∑ j : Fin R,
        (2 * Real.pi * |(k : ℝ)| / 2 ^ (j.val + 1)) * (∑ u, lam u * w u) := by
      simp only [mul_sum]
    _ ≤ ∑ j : Fin R,
        (2 * Real.pi * |(k : ℝ)| / 2 ^ (j.val + 1)) * C := by
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = (2 * Real.pi * |(k : ℝ)| * C) *
        (∑ j : Fin R, (1 : ℝ) / 2 ^ (j.val + 1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ 2 * Real.pi * |(k : ℝ)| * C :=
      mul_le_of_le_one_right (by positivity) (sum_binary_weights_le_one R)

/-- Uniform lower bound for the marked product; the dimension may grow with R. -/
theorem norm_poissonTau_ge (π : MarkDensity) (R : ℕ) (k : ℤ) {C : ℝ}
    (hπ : ∀ γ, 0 ≤ π R γ) (hC : 0 ≤ C)
    (hmoment : ∑ γ : OddResidue R, π R γ * (γ.val.val : ℝ) ≤ C) :
    Real.exp (-(2 * Real.pi * |(k : ℝ)| * C)) ≤
      ‖poissonTau π R (thetaTau R k)‖ := by
  have hbound := norm_poisson_exponent_le R k
    (fun γ : OddResidue R => (γ.val.val : ℝ)) (π R)
    (fun _ => Nat.cast_nonneg _) hπ hC hmoment
  unfold poissonTau thetaTau
  simp_rw [← Complex.exp_sum]
  exact (Real.exp_le_exp.mpr (neg_le_neg hbound)).trans
    (exp_neg_norm_le_norm_exp _)

/-- The unmarked exponent is the one-point mark distribution. -/
theorem norm_poissonMinus_ge (R : ℕ) (k : ℤ) :
    Real.exp (-(2 * Real.pi * |(k : ℝ)|)) ≤
      ‖poissonMinus R (thetaMinus R k)‖ := by
  have hb := norm_poisson_exponent_le (ι := Unit) R k
    (fun _ => 1) (fun _ => 1) (C := 1)
    (by simp) (by simp) (by norm_num) (by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one,
    one_mul, mul_one] at hb
  unfold poissonMinus thetaMinus
  rw [← Complex.exp_sum]
  exact (Real.exp_le_exp.mpr (neg_le_neg hb)).trans
    (exp_neg_norm_le_norm_exp _)

end
end LambertDigits.Digits.Laws

import LambertDigits.Probability.Prefixes

/-!
# Complex finite expectation and prefix conditioning

The complex average is reduced componentwise to the established real
prefix conditioning. Version equalities are required only on the support
of the original law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

def expectationC {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℂ) : ℂ :=
  ∑ x, (P x : ℂ) * f x

@[simp] theorem expectation_c_re {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℂ) :
    (expectationC P f).re = expectation P (fun x => (f x).re) := by
  simp [expectationC, expectation, Complex.mul_re]

@[simp] theorem expectation_c_im {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℂ) :
    (expectationC P f).im = expectation P (fun x => (f x).im) := by
  simp [expectationC, expectation, Complex.mul_im]

theorem expectation_c_constant {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP1 : ∑ x, P x = 1) (c : ℂ) : expectationC P (fun _ => c) = c := by
  simp only [expectationC, ← Finset.sum_mul, ← Complex.ofReal_sum, hP1,
    Complex.ofReal_one, one_mul]

@[simp] theorem expectation_c_zero {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) :
    expectationC P (fun _ => 0) = 0 := by simp [expectationC]

theorem expectation_c_add {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f g : Ω → ℂ) :
    expectationC P (fun x => f x + g x) = expectationC P f + expectationC P g := by
  simp [expectationC, mul_add, Finset.sum_add_distrib]

theorem expectation_c_sub {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f g : Ω → ℂ) :
    expectationC P (fun x => f x - g x) = expectationC P f - expectationC P g := by
  simp [expectationC, mul_sub, Finset.sum_sub_distrib]

theorem expectation_c_mul_const {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (f : Ω → ℂ) (c : ℂ) :
    expectationC P (fun x => f x * c) = expectationC P f * c := by
  simp only [expectationC, mul_assoc, Finset.sum_mul]

theorem expectation_c_sum {Ω ι : Type*} [Fintype Ω] (P : Ω → ℝ)
    (T : Finset ι) (f : ι → Ω → ℂ) :
    expectationC P (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, expectationC P (f i) := by
  simp only [expectationC, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expectation_c_congr_support {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (f g : Ω → ℂ) (hfg : ∀ x, P x ≠ 0 → f x = g x) :
    expectationC P f = expectationC P g := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x = 0
  · simp [hx]
  · rw [hfg x hx]

theorem norm_expectation_c_le {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (f : Ω → ℂ) :
    ‖expectationC P f‖ ≤ expectation P (fun x => ‖f x‖) := by
  calc
    ‖expectationC P f‖ ≤ ∑ x, ‖(P x : ℂ) * f x‖ := norm_sum_le _ _
    _ = expectation P (fun x => ‖f x‖) := by
      simp [expectation, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hP]

variable {α : Type*} [Fintype α] {k : ℕ}

/-- The complex conditional average; both components use the same prefix mass. -/
def conditionalExpectationC (P : (Fin k → α) → ℝ) (n : ℕ)
    (f : (Fin k → α) → ℂ) (x : Fin k → α) : ℂ :=
  ⟨conditionalExpectation P n (fun y => (f y).re) x,
    conditionalExpectation P n (fun y => (f y).im) x⟩

theorem conditional_expectation_c_constant (P : (Fin k → α) → ℝ) (n : ℕ)
    (f : (Fin k → α) → ℂ) : predictable n (conditionalExpectationC P n f) := by
  intro x y h
  apply Complex.ext
  · exact conditional_expectation_constant P n _ x y h
  · exact conditional_expectation_constant P n _ x y h

theorem conditional_expectation_c_row {P : (Fin k → α) → ℝ}
    (q : Fin k → α → ℝ) (i : Fin k) (f : (Fin k → α) → α → ℂ)
    (hf : ∀ z, predictable i.val (fun x => f x z))
    {x : Fin k → α} (hx : prefixMass P i.val x ≠ 0) :
    conditionalExpectationC P i.val (fun y => f y (y i)) x =
      ∑ z, (conditionalRow P q i x z : ℂ) * f x z := by
  apply Complex.ext
  · simp [conditionalExpectationC, Complex.mul_re]
    exact conditional_expectation_row q i (fun y z => (f y z).re)
      (fun z => (hf z).comp Complex.re) hx
  · simp [conditionalExpectationC, Complex.mul_im]
    exact conditional_expectation_row q i (fun y z => (f y z).im)
      (fun z => (hf z).comp Complex.im) hx

private theorem real_innovation_test {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (n : ℕ) (f a g : (Fin k → α) → ℝ)
    (hg : predictable n g)
    (ha : ∀ x, P x ≠ 0 → conditionalExpectation P n f x = a x) :
    expectation P (fun x => g x * (f x - a x)) = 0 := by
  have haE : expectation P (fun x => g x * a x) =
      expectation P (fun x => g x * conditionalExpectation P n f x) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x = 0
    · simp [hx]
    · dsimp only
      rw [ha x hx]
  have he := conditional_expectation_test hP n f g hg
  simp only [mul_sub]
  rw [expectation_sub, haE, he, sub_self]

/-- Complex innovations are orthogonal to every predictable complex test. -/
theorem complex_innovation_test {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (n : ℕ) (f a g : (Fin k → α) → ℂ)
    (hg : predictable n g)
    (ha : ∀ x, P x ≠ 0 → conditionalExpectationC P n f x = a x) :
    expectationC P (fun x => g x * (f x - a x)) = 0 := by
  have hare : ∀ x, P x ≠ 0 →
      conditionalExpectation P n (fun y => (f y).re) x = (a x).re := by
    intro x hx
    exact congrArg Complex.re (ha x hx)
  have haim : ∀ x, P x ≠ 0 →
      conditionalExpectation P n (fun y => (f y).im) x = (a x).im := by
    intro x hx
    exact congrArg Complex.im (ha x hx)
  have hrr := real_innovation_test hP n (fun x => (f x).re)
    (fun x => (a x).re) (fun x => (g x).re) (hg.comp Complex.re) hare
  have hri := real_innovation_test hP n (fun x => (f x).im)
    (fun x => (a x).im) (fun x => (g x).re) (hg.comp Complex.re) haim
  have hir := real_innovation_test hP n (fun x => (f x).re)
    (fun x => (a x).re) (fun x => (g x).im) (hg.comp Complex.im) hare
  have hii := real_innovation_test hP n (fun x => (f x).im)
    (fun x => (a x).im) (fun x => (g x).im) (hg.comp Complex.im) haim
  apply Complex.ext
  · simpa only [expectation_c_re, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, expectation_sub, hrr, hii, sub_self, Complex.zero_re]
  · simpa only [expectation_c_im, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, expectation_add, hri, hir, add_zero, Complex.zero_im]

end LambertDigits.Probability

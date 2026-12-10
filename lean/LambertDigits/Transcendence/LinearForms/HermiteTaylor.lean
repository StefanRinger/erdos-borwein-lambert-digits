import LambertDigits.Transcendence.LinearForms.HermiteRationalContour
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Local Taylor replacement with normalized jets

The finite Taylor function is entire, has the correct jets, and remains
bounded by twice the jet bound on the circle of radius 1/2.
-/

noncomputable section

open scoped BigOperators
open Complex Metric Set

namespace LambertDigits.Transcendence.LinearForms

def hermiteTaylor (f : ℂ → ℂ) (a : ℂ) (h : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range h, ((w - a) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f a

/-- The finite Taylor function is entire independently of regularity of the initial function. -/
theorem hermiteTaylor_differentiable (f : ℂ → ℂ) (a : ℂ) (h : ℕ) :
    Differentiable ℂ (hermiteTaylor f a h) := by
  unfold hermiteTaylor
  fun_prop

/-- Below the truncation order, all actual derivatives agree. -/
theorem hermiteTaylor_jet (f : ℂ → ℂ) (a : ℂ) (h m : ℕ) (hm : m < h) :
    iteratedDeriv m (hermiteTaylor f a h) a = iteratedDeriv m f a := by
  let g : ℂ → ℂ := fun z => ∑ j ∈ Finset.range h,
    (z ^ j / (j.factorial : ℂ)) * iteratedDeriv j f a
  change iteratedDeriv m (fun w => g (w - a)) a = _
  rw [iteratedDeriv_comp_sub_const m g a]
  dsimp only
  rw [sub_self]
  dsimp only [g]
  simp (disch := fun_prop) only [iteratedDeriv_fun_sum, iteratedDeriv_mul_const_field,
    iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  simp [ite_div, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hm),
    Nat.factorial_ne_zero]

/-- The norm of the Taylor function on the small disk follows from the normalized jet values. -/
theorem hermiteTaylor_bound (f : ℂ → ℂ) (a : ℂ) (h : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hjet : ∀ j < h, ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j f a‖ ≤ δ)
    {w : ℂ} (hw : ‖w - a‖ ≤ (1 / 2 : ℝ)) : ‖hermiteTaylor f a h w‖ ≤ 2 * δ := by
  unfold hermiteTaylor
  calc
    ‖∑ j ∈ Finset.range h, ((w - a) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f a‖
        ≤ ∑ j ∈ Finset.range h,
          ‖((w - a) ^ j / (j.factorial : ℂ)) * iteratedDeriv j f a‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range h, (1 / 2 : ℝ) ^ j * δ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [div_eq_mul_inv, mul_assoc, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw j)
        (hjet j (Finset.mem_range.mp hj)) (norm_nonneg _) (by positivity)
    _ = (∑ j ∈ Finset.range h, (1 / 2 : ℝ) ^ j) * δ := by rw [Finset.sum_mul]
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (sum_geometric_two_le h) hδ

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermiteTaylor_differentiable
#print axioms LambertDigits.Transcendence.LinearForms.hermiteTaylor_jet
#print axioms LambertDigits.Transcendence.LinearForms.hermiteTaylor_bound

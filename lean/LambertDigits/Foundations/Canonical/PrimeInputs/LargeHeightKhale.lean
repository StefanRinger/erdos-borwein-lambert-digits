import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.LargeHeightEuler
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khale's region and the small moduli

The L-function is Mathlib's analytically continued function. Moduli 1 and 2
are treated through the principal character modulo 3; no uncited zero-free
region around a possible exceptional real zero is assumed.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The positive denominator written out in the cited theorem. -/
def khaleDenominator (q : ℕ) (v : ℝ) : ℝ :=
  (21 / 2 : ℝ) * Real.log (q : ℝ) +
    (123 / 2 : ℝ) * (Real.log |v|) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log |v|)) ^ (1 / 3 : ℝ)

/-- Khale for q≥3 implies the same zero-free region on Re s>0 for q=1,2,
with q replaced by max(3,q) in the denominator. -/
theorem khale_zero_free_all_moduli (hKhale : khaleZeroFree)
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hsre : 0 < s.re) (him : 10 ≤ |s.im|)
    (hregion : 1 - 1 / khaleDenominator (max 3 q) s.im ≤ s.re) :
    χ.LFunction s ≠ 0 := by
  have hs : s ≠ 1 := by
    intro he
    rw [he] at him
    norm_num at him
  by_cases hq3 : 3 ≤ q
  · have hm : max 3 q = q := max_eq_right hq3
    rw [hm] at hregion
    exact hKhale q hq3 χ s him hregion
  · have hq2 : q ≤ 2 := by omega
    have hm : max 3 q = 3 := max_eq_left (by omega)
    rw [hm] at hregion
    have h3 : (1 : DirichletCharacter ℂ 3).LFunction s ≠ 0 :=
      hKhale 3 (by norm_num) 1 s him hregion
    have hz : riemannZeta s ≠ 0 := by
      intro hz
      apply h3
      rw [← DirichletCharacter.LFunctionTrivChar,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs, hz, mul_zero]
    have hcases : q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl
    · simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    · rw [character_level_two χ]
      exact principal_LFunction_ne_zero hs hsre hz

#print axioms prime_eulerFactor_ne_zero
#print axioms khale_zero_free_all_moduli

end LambertDigits.PrimeInputs

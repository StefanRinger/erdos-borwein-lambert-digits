import LambertDigits.Additive.Model.Nonvalues
import LambertDigits.Additive.Model.TMultiple
import LambertDigits.Additive.Model.TameNonvalues

/-! # The correlation-free part of the additive shift theorem

This proves LambertDigits.Additive.Model.thm_3_39_i.
No natural correlation result is used.
-/

noncomputable section
open LambertDigits.Additive.Model

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(i)); thm:main-missing (Theorem B(i)).
The nonvalue lower bounds and linearly many multiply represented heights
do not use a correlation input. Source declaration: LambertDigits.Additive.Model.thm_3_39_i.
-/
theorem additiveLowerBounds (w : ℕ → ℕ) (hw : Class w) :
    (∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic w Y : ℝ)) ∧
    (Real.exp (-1) ≤
      LambertDigits.Arithmetic.Model.lowerNaturalDensity (LambertDigits.Arithmetic.Model.positiveImage (shift w))ᶜ) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo w x : ℝ)) := by
  have hvoid : tameNonvalues w :=
    dyadic_lower_bound_from_tame_case hw (Real.exp (-1)) all_tame_nonvalues
  have hglobal := global_of_dyadic w (Real.exp (-1)) hvoid
  exact ⟨hvoid, lowerDensity_of_global w (Real.exp (-1)) hglobal,
    multiple_from_nonvalues hw hglobal⟩

end LambertDigits.Additive

#check @LambertDigits.Additive.additiveLowerBounds
#print axioms LambertDigits.Additive.additiveLowerBounds

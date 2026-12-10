import LambertDigits.Probability.Coupling.Assumptions
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Foundations.Canonical.Arithmetic_Model.Endpoints
import LambertDigits.Arithmetic.Model.ModelImportAdapter

/-! The conclusions are literally those of `LambertDigits.Foundations.Canonical.Arithmetic_Model.Endpoints`. Only the four
core assumptions have been replaced by the established LambertDigits.Probability exports.
`LambertDigits.Arithmetic.Model.modelLemma26` remains, and Theorem also uses EPSLinear. The separate
optional minus multiple-representation statement retains its own pair upper
bound EPSMinusLinear.

The second theorem block uses only the existing adapter
`LambertDigits.Arithmetic.Model.model_lemma26_of_uniform`.
-/

namespace LambertDigits.Probability.Coupling
open LambertDigits.Arithmetic.Model

theorem theorem_3_1_a (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic Y : ℝ) :=
  LambertDigits.Arithmetic.Model.theorem_3_1_a core_empty_contract core_budget_contract core_projection_contract hModell

theorem theorem_3_1_b (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (V x : ℝ) :=
  LambertDigits.Arithmetic.Model.theorem_3_1_b core_empty_contract core_budget_contract core_projection_contract hModell

theorem theorem_3_1_c (hModell : modelLemma26) (hEPS : EPSLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo x : ℝ) :=
  LambertDigits.Arithmetic.Model.theorem_3_1_c core_empty_contract core_budget_contract core_projection_contract hModell hEPS

theorem proposition_3_17_i_plus (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cplus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card :=
  LambertDigits.Arithmetic.Model.proposition_3_17_i_plus core_collision_contract core_budget_contract core_projection_contract hModell

theorem proposition_3_17_i_minus (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cminus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card :=
  LambertDigits.Arithmetic.Model.proposition_3_17_i_minus core_collision_contract core_budget_contract core_projection_contract hModell

theorem minus_dyadic (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (VdyadicMinus Y : ℝ) :=
  LambertDigits.Arithmetic.Model.minus_dyadic core_empty_contract core_budget_contract core_projection_contract hModell

theorem minus_global (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (Vminus x : ℝ) :=
  LambertDigits.Arithmetic.Model.minus_global core_empty_contract core_budget_contract core_projection_contract hModell

theorem minus_multiple (hModell : modelLemma26)
    (hPaar : EPSMinusLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (MtwoMinus x : ℝ) :=
  LambertDigits.Arithmetic.Model.minus_multiple core_empty_contract core_budget_contract core_projection_contract hModell hPaar

theorem theorem31_densities (hModell : modelLemma26) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hPlus)ᶜ ∧
      upperNaturalDensity (positiveImage hPlus) ≤ 1 - Real.exp (-1) :=
  LambertDigits.Arithmetic.Model.theorem31_densities core_empty_contract core_budget_contract core_projection_contract hModell

theorem minus_densities (hModell : modelLemma26) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hMinus)ᶜ ∧
      upperNaturalDensity (positiveImage hMinus) ≤ 1 - Real.exp (-1) :=
  LambertDigits.Arithmetic.Model.minus_densities core_empty_contract core_budget_contract core_projection_contract hModell

/-! ## The same statements under the uniform form of Model Lemma
-/

theorem theorem_3_1_a_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic Y : ℝ) :=
  theorem_3_1_a (model_lemma26_of_uniform hModell)

theorem theorem_3_1_b_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (V x : ℝ) :=
  theorem_3_1_b (model_lemma26_of_uniform hModell)

theorem theorem_3_1_c_uniform (hModell : modelLemma26Uniform) (hEPS : EPSLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo x : ℝ) :=
  theorem_3_1_c (model_lemma26_of_uniform hModell) hEPS

theorem proposition_3_17_i_plus_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cplus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card :=
  proposition_3_17_i_plus (model_lemma26_of_uniform hModell)

theorem proposition_3_17_i_minus_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cminus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card :=
  proposition_3_17_i_minus (model_lemma26_of_uniform hModell)

theorem minus_dyadic_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (VdyadicMinus Y : ℝ) :=
  minus_dyadic (model_lemma26_of_uniform hModell)

theorem minus_global_uniform (hModell : modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (Vminus x : ℝ) :=
  minus_global (model_lemma26_of_uniform hModell)

theorem minus_multiple_uniform (hModell : modelLemma26Uniform)
    (hPaar : EPSMinusLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (MtwoMinus x : ℝ) :=
  minus_multiple (model_lemma26_of_uniform hModell) hPaar

theorem theorem31_densities_uniform (hModell : modelLemma26Uniform) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hPlus)ᶜ ∧
      upperNaturalDensity (positiveImage hPlus) ≤ 1 - Real.exp (-1) :=
  theorem31_densities (model_lemma26_of_uniform hModell)

theorem minus_densities_uniform (hModell : modelLemma26Uniform) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hMinus)ᶜ ∧
      upperNaturalDensity (positiveImage hMinus) ≤ 1 - Real.exp (-1) :=
  minus_densities (model_lemma26_of_uniform hModell)

/-! ## Explicit axiom output for all final statements and core contracts -/

#print axioms core_empty_contract
#print axioms core_projection_contract
#print axioms core_budget_contract
#print axioms core_collision_contract
#print axioms theorem_3_1_a
#print axioms theorem_3_1_a_uniform
#print axioms theorem_3_1_b
#print axioms theorem_3_1_b_uniform
#print axioms theorem_3_1_c
#print axioms theorem_3_1_c_uniform
#print axioms proposition_3_17_i_plus
#print axioms proposition_3_17_i_plus_uniform
#print axioms proposition_3_17_i_minus
#print axioms proposition_3_17_i_minus_uniform
#print axioms minus_dyadic
#print axioms minus_dyadic_uniform
#print axioms minus_global
#print axioms minus_global_uniform
#print axioms minus_multiple
#print axioms minus_multiple_uniform
#print axioms theorem31_densities
#print axioms theorem31_densities_uniform
#print axioms minus_densities
#print axioms minus_densities_uniform

end LambertDigits.Probability.Coupling

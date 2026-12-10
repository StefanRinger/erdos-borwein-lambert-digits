import LambertDigits.Arithmetic.Model.Multiple
import LambertDigits.Arithmetic.Model.Reduction
import LambertDigits.Arithmetic.Model.CollisionClosure
import LambertDigits.Arithmetic.Model.MinusElementary
import LambertDigits.Arithmetic.Model.MinusReduction
import LambertDigits.Arithmetic.Model.Density
import LambertDigits.Arithmetic.Model.MinusCollisionClosure
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # Theorem with the external inputs stated precisely

The finite contract S-V and the countable contracts S-B and S-P
are probability inputs. The optional collision conclusions use S-K in place of S-V.
The only arithmetic input is Model Lemma; the divisor-density statement the corresponding statement
is established in `DivisorDensityClosure` without mathematical hypotheses.
Part (c) additionally uses the named literature assumption on source pairs.
-/

namespace LambertDigits.Arithmetic.Model

theorem theorem_3_1_a (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (Vdyadic Y : ℝ) :=
  empty_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5

theorem theorem_3_1_b (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (V x : ℝ) :=
  empty_global_of_empty_dyadic
    (empty_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5)

theorem theorem_3_1_c (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hEPS : EPSLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (Mtwo x : ℝ) :=
  multiple_linear_of_empty_dyadic_eps
    (empty_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5) hEPS

/-- Proposition: the collision lower bound holds for the full
    dilation mean, and need not hold at an individual source scale.
-/
theorem proposition_3_17_i_plus (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cplus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card := by
  intro ε hε
  obtain ⟨Y0, hY0, hY⟩ := collision_mean_lower_of_contracts
    hKollision hBudget hProjektion hModell divisor_density_lemma_a5 ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hlarge
  simpa only [PaperArray.collisionMean_eq, PaperParameter.N] using hY Y hlarge

/-- Proposition, minus case: unordered source pairs in the
    full dilation mean, without a literature assumption on pair upper bounds.
-/
theorem proposition_3_17_i_minus (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → 1 / 2 - ε ≤
        (∑ d ∈ PaperArray.fullWords Y,
          Cminus ((PaperParameter.D Y : ℝ) * Y / d)) /
            (PaperArray.fullWords Y).card := by
  intro ε hε
  obtain ⟨Y0, hY0, hY⟩ := collision_mean_minus_lower_of_contracts
    hKollision hBudget hProjektion hModell divisor_density_lemma_a5 ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hlarge
  simpa only [MinusArray.collisionMean_eq, PaperParameter.N] using hY Y hlarge

/-! ## Optional minus branch under the same basic contracts

The additional pair upper bound in `minus_multiple` is a separate
hypothetical input. The supplied sources establish EPS III for the plus case;
no transfer to the minus case is assumed.
-/

theorem minus_dyadic (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, 1 ≤ Y0 ∧
      ∀ Y : ℝ, Y0 ≤ Y → (Real.exp (-1) - ε) * Y ≤ (VdyadicMinus Y : ℝ) :=
  empty_minus_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5

theorem minus_global (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → (Real.exp (-1) - ε) * x ≤ (Vminus x : ℝ) :=
  empty_minus_global_of_empty_minus_dyadic
    (empty_minus_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5)

theorem minus_multiple (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26)
    (hPaar : EPSMinusLinear) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → c * x ≤ (MtwoMinus x : ℝ) :=
  multiple_minus_linear_of_empty_minus_dyadic_eps
    (empty_minus_dyadic_of_contracts hLeer hBudget hProjektion hModell divisor_density_lemma_a5) hPaar

/-- Theorem, stated explicitly in terms of lower/upper natural densities.
    The existence of an ordinary natural density is not asserted.
-/
theorem theorem31_densities (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hPlus)ᶜ ∧
      upperNaturalDensity (positiveImage hPlus) ≤ 1 - Real.exp (-1) :=
  plus_densities_of_empty_global (theorem_3_1_b hLeer hBudget hProjektion hModell)

theorem minus_densities (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) :
    Real.exp (-1) ≤ lowerNaturalDensity (positiveImage hMinus)ᶜ ∧
      upperNaturalDensity (positiveImage hMinus) ≤ 1 - Real.exp (-1) :=
  minus_densities_of_empty_global (minus_global hLeer hBudget hProjektion hModell)

#print axioms theorem_3_1_a
#print axioms theorem_3_1_b
#print axioms theorem_3_1_c
#print axioms proposition_3_17_i_plus
#print axioms proposition_3_17_i_minus
#print axioms minus_dyadic
#print axioms minus_global
#print axioms minus_multiple
#print axioms theorem31_densities
#print axioms minus_densities

end LambertDigits.Arithmetic.Model

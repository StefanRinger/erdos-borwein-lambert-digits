import LambertDigits.Foundations.Analytic.PoissonMaximumAtom
import LambertDigits.Foundations.Analytic.ArithmeticAntipinningCore
import LambertDigits.Arithmetic.Model.ConcreteKernelConnection
import LambertDigits.Arithmetic.Model.MinusModelField
import LambertDigits.Additive.Model.TameKernelBudget

/-!
# Actual maximum Poisson atoms in the original arithmetic fields

The plus, minus and tame additive model fields retain their original source
law, target lists, incidence count and multiplicity. Their existing projection
proofs are adapted only to use the attained Poisson maximum instead of its
larger practical cap. The finite antipinning theorem is then instantiated
with these actual fields, without a new budget or projection contract.
-/

noncomputable section
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped Classical

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

section Plus
open LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the original plus-omega field has reference atoms bounded
by the actual maximum Poisson atom of its unchanged mean. -/
theorem plusOmegaReferenceMaximum (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ∀ s i a, (kernelField Y η gut K).referenceHitMass s i a ≤
      poissonMaximumAtom (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (kernelField Y η gut K)
    (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (list Y η gut) (kernel_field_projection Y η gut K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k Y) (budgetData Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η gut s (K s)
  · exact list_one_read_value Y η gut
  · exact (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)).le
  · intro s i y
    exact budget_data_q_atom_le Y η gut s (K s) _
      (poissonMassLeMaximumAtom (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) i y

/-- Paper: eq:arith-antipin (Equation B.40), the actual finite plus-omega
square sum with the original incidence count, original m1 and literal
maximum Poisson atom in both terms of the majorant. -/
theorem plusOmegaMaximumAntipinning (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η)
    (hsmall : poissonMaximumAtom (poissonMean Y) ≤ Real.exp (-6))
    (hm1 : 0 ≤ m1 Y) :
    (LambertDigits.Probability.Coupling.toCore (kernelField Y η gut K)).S2 / (I Y η : ℝ) ≤
      Real.sqrt (poissonMaximumAtom (poissonMean Y)) +
        3 * m1 Y * (kernelField Y η gut K).Kbar /
          ((I Y η : ℝ) * Real.log (1 / poissonMaximumAtom (poissonMean Y))) := by
  exact arithmeticFiniteAntipinning (kernelField Y η gut K)
    (kernel_field_geometry Y η hη hdQ gut K) hI
    (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) hsmall
    (plusOmegaReferenceMaximum Y η gut K) (Nat.floor_le hm1)

end Plus

section Minus
open LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the original minus-omega field has the same actual
maximum Poisson atom with its genuine negative target lists. -/
theorem minusOmegaReferenceMaximum (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    ∀ s i a, (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η gut K).referenceHitMass s i a ≤
      poissonMaximumAtom (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η gut K)
    (fun s => (budgetData Y η gut s (K s)).X)
    (fun s => (budgetData Y η gut s (K s)).q)
    (LambertDigits.Arithmetic.Model.MinusArray.list Y η gut)
    (LambertDigits.Arithmetic.Model.MinusArray.kernel_field_projection Y η gut K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k Y) (budgetData Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac Y η gut s (K s)
  · exact LambertDigits.Arithmetic.Model.MinusArray.list_one_read_value Y η gut
  · exact (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)).le
  · intro s i y
    exact budget_data_q_atom_le Y η gut s (K s) _
      (poissonMassLeMaximumAtom (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) i y

/-- Paper: eq:arith-antipin (Equation B.40), the original minus-omega
finite square sum satisfies the literal maximum-atom majorant with its
unchanged arithmetic incidence count and multiplicity parameter. -/
theorem minusOmegaMaximumAntipinning (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η)
    (hsmall : poissonMaximumAtom (poissonMean Y) ≤ Real.exp (-6))
    (hm1 : 0 ≤ m1 Y) :
    (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η gut K)).S2 /
      (I Y η : ℝ) ≤
      Real.sqrt (poissonMaximumAtom (poissonMean Y)) +
        3 * m1 Y * (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η gut K).Kbar /
          ((I Y η : ℝ) * Real.log (1 / poissonMaximumAtom (poissonMean Y))) := by
  exact arithmeticFiniteAntipinning (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η gut K)
    (LambertDigits.Arithmetic.Model.MinusArray.kernel_field_geometry Y η hη hdQ gut K) hI
    (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) hsmall
    (minusOmegaReferenceMaximum Y η gut K) (Nat.floor_le hm1)

end Minus

section Tame
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the original enlarged tame additive model field has
reference atoms bounded by the actual maximum of its Poisson law. -/
theorem tamePlusReferenceMaximum (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    ∀ s i a, (modelField f C Y η gut K).referenceHitMass s i a ≤
      poissonMaximumAtom (poissonMean Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (modelField f C Y η gut K)
    (fun s => (budgetData C Y η gut s (K s)).X)
    (fun s => (budgetData C Y η gut s (K s)).q)
    (list f C Y η gut) (model_field_is_list_projection f C Y η gut K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (budgetData C Y η gut s (K s))).1
  · intro s
    exact budget_data_raw_ac C Y η gut s (K s)
  · exact list_one_read_value f C Y η gut
  · exact (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)).le
  · intro s i y
    exact budget_data_q_atom_le C Y η gut s (K s) _
      (poissonMassLeMaximumAtom (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) i y

/-- Paper: eq:arith-antipin (Equation B.40), the original tame additive
field satisfies the literal maximum-atom antipinning bound, retaining
its enlarged incidence count and the original m1 parameter. -/
theorem tamePlusMaximumAntipinning {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hI : 0 < TameParameters.I C Y η)
    (hsmall : poissonMaximumAtom (poissonMean Y) ≤ Real.exp (-6))
    (hm1 : 0 ≤ m1 Y) :
    (LambertDigits.Probability.Coupling.toCore (modelField f C Y η gut K)).S2 /
      (TameParameters.I C Y η : ℝ) ≤
      Real.sqrt (poissonMaximumAtom (poissonMean Y)) +
        3 * m1 Y * (modelField f C Y η gut K).Kbar /
          ((TameParameters.I C Y η : ℝ) *
            Real.log (1 / poissonMaximumAtom (poissonMean Y))) := by
  exact arithmeticFiniteAntipinning (modelField f C Y η gut K)
    (model_field_geometry hf C hC Y η hη hdQ gut K) hI
    (poissonMaximumAtomPos (LambertDigits.Arithmetic.Model.PaperArray.poisson_mean_nonneg Y)) hsmall
    (tamePlusReferenceMaximum f C Y η gut K) (Nat.floor_le hm1)

end Tame
end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.plusOmegaReferenceMaximum
#print axioms LambertDigits.Foundations.Analytic.minusOmegaReferenceMaximum
#print axioms LambertDigits.Foundations.Analytic.tamePlusReferenceMaximum
#print axioms LambertDigits.Foundations.Analytic.plusOmegaMaximumAntipinning
#print axioms LambertDigits.Foundations.Analytic.minusOmegaMaximumAntipinning
#print axioms LambertDigits.Foundations.Analytic.tamePlusMaximumAntipinning

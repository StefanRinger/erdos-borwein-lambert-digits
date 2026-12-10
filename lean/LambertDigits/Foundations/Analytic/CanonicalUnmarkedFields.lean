import LambertDigits.Foundations.Analytic.EmptyIncidenceField
import LambertDigits.Arithmetic.Model.MinusModelField
import LambertDigits.Sieve.Endpoints
import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Additive.Model.TameInitialClasses

/-! canonical totalizations of the original unmarked fields.
The constructors follow LambertDigits.Poisson.Hits.plusModelFamily and
LambertDigits.Poisson.Hits.minusModelFamily, now at every retained fraction.
All coupling thresholds are proved providers, not assumptions.
-/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The original plus-omega field at every real scale and retained fraction,
using the original initial weights also below the proved coupling threshold. -/
def canonicalPlusOmegaField (Y η : ℝ) : ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η (LambertDigits.Arithmetic.Model.PaperArray.goodClass Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- The original minus-omega field, with the same original source coupling
and initial weights as its positive counterpart. -/
def canonicalMinusOmegaField (Y η : ℝ) : ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η (LambertDigits.Arithmetic.Model.PaperArray.goodClass Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- The original tame additive plus field at every real scale, totalized
only below the already proved source-coupling threshold. -/
def canonicalTamePlusField (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) :
    ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η)
      (LambertDigits.Additive.Model.TameModel.k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s) then
    LambertDigits.Additive.Model.TameModel.modelField f C Y η
      (LambertDigits.Additive.Model.TameModel.goodClass C Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- Paper: eq:arith-antipin (Equation B.40), eq:arith-merged-antipin
(Equation B.48), and eq:arith-merged-mean (Equation B.49), the plus-omega
totalization is eventually the actual original field without a model assumption. -/
theorem canonicalPlusOmegaEventuallyActual (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        canonicalPlusOmegaField Y η =
          LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η (LambertDigits.Arithmetic.Model.PaperArray.goodClass Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := LambertDigits.Sieve.model_lemma26
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalPlusOmegaField, dif_pos h]⟩

/-- Paper: eq:arith-antipin (Equation B.40), eq:arith-merged-antipin
(Equation B.48), and eq:arith-merged-mean (Equation B.49), the minus-omega
totalization is eventually the actual original field without a model assumption. -/
theorem canonicalMinusOmegaEventuallyActual (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        canonicalMinusOmegaField Y η =
          LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η (LambertDigits.Arithmetic.Model.PaperArray.goodClass Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := LambertDigits.Sieve.model_lemma26
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalMinusOmegaField, dif_pos h]⟩

/-- Paper: eq:arith-antipin (Equation B.40), eq:arith-merged-antipin
(Equation B.48), and eq:arith-merged-mean (Equation B.49), the tame-plus
totalization is eventually the actual original field without a model assumption. -/
theorem canonicalTamePlusEventuallyActual (f : ℕ → ℕ) (C : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        canonicalTamePlusField f C Y η = LambertDigits.Additive.Model.TameModel.modelField f C Y η
          (LambertDigits.Additive.Model.TameModel.goodClass C Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := LambertDigits.Additive.Model.TameParameters.model_coupling_threshold C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalTamePlusField, dif_pos h]⟩

#print axioms canonicalPlusOmegaEventuallyActual
#print axioms canonicalMinusOmegaEventuallyActual
#print axioms canonicalTamePlusEventuallyActual
end LambertDigits.Foundations.Analytic

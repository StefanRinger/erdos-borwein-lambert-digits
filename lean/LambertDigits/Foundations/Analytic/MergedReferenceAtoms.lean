import LambertDigits.Foundations.Analytic.MergedReadFibers
import LambertDigits.NumberFields.Galois.ResonanceEmptyField

/-! actual merged reference atoms with the sharp read-fibre factor.
Provenance: proof of LambertDigits.NumberFields.Galois.EmptyLists.list_reference_sum_le in
LambertDigits.NumberFields.Galois/ResonanceEmptyAtom.lean; proof of LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField.field_atom
in LambertDigits.NumberFields.Galois/ResonanceEmptyField.lean. Only the finite fibre majorant is sharpened.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois

/-- Paper: eq:arith-merged-antipin (Equation B.48), reference mass for a
whole-height event, with the literal factor ceil(r/t). -/
theorem mergedListReferenceSumLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop) (u : ℕ)
    (q : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) (hatom : ∀ y, q y ≤ η)
    (a : Fin (ds.card * (ell - x₀))) :
    (∑' y : ℕ, if a ∈ EmptyLists.list r t ds x₀ ell L s κ keep u y then q y else 0) ≤
      (Nat.ceil ((r : ℝ) / t) : ℝ) * η := by
  let T := (range (r * L + 1)).filter
    (fun y => a ∈ EmptyLists.list r t ds x₀ ell L s κ keep u y)
  have hcover (y : ℕ)
      (hy : a ∈ EmptyLists.list r t ds x₀ ell L s κ keep u y) : y ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hy⟩
    by_contra hn
    have hh := EmptyLists.list_empty_of_large_read (ds := ds) (κ := κ) (keep := keep)
      (u := u) (x₀ := x₀) (ell := ell) (s := s) ht (by omega : r * L < y)
    rw [hh] at hy
    exact Finset.notMem_empty a hy
  have hT := mergedReadFiberCardLe hr ht hpos x₀ ell L s κ keep u a (range (r * L + 1))
  rw [tsum_eq_sum (s := T) (fun y hy => by
    have hn : a ∉ EmptyLists.list r t ds x₀ ell L s κ keep u y := fun h => hy (hcover y h)
    simp only [if_neg hn])]
  calc
    _ ≤ ∑ _y ∈ T, η := by
      apply Finset.sum_le_sum
      intro y hy
      split_ifs
      · exact hatom y
      · exact hη
    _ = (T.card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.ceil ((r : ℝ) / t) : ℝ) * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hη

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-antipin (Equation B.48), any actual Poisson
atom cap gives the literal ceil(r/t) whole-event reference bound. -/
theorem mergedFieldReferenceAtomWithCap (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    (hatom : ∀ j, poissonMass (ActiveSourceModel.mean d.factors.P₀ Y) j ≤ η₀) :
    ∀ s i a, (field d r C Y η good K).referenceHitMass s i a ≤
      (Nat.ceil ((r : ℝ) / t) : ℝ) * η₀ := by
  have hm := (LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => (ActiveSourceModel.budgetData (K s)
      (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s)
      (fun i => read C Y η good s i.val)).q)
    (ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η))
    (field_projection d r C Y η good K)
    (fun s => (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (ActiveSourceModel.budgetData (K s) _)).1)
    (fun s => ActiveSourceModel.budget_data_raw_ac (K s) _)).2
  intro s i a
  rw [hm]
  by_cases ha : keepSupport d C Y η s i a
  · simp only [ListFilter.list, Finset.mem_filter, ha, and_true]
    exact mergedListReferenceSumLe hr (by have := d.one_le_t; omega)
      (fun _ ha => dilations_pos ha) _ _ _ _ _ _ _ _ hη₀
      (fun y => ActiveSourceModel.budget_data_q_atom_le (K s) _ _
        hatom i y) a
  · simp only [ListFilter.list, Finset.mem_filter, ha, and_false, if_false, tsum_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hη₀

/-- Paper: eq:arith-merged-antipin (Equation B.48), a separate practical
comparison cap for the actual merged support field. -/
theorem mergedFieldReferenceAtom (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hμ : 2 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C Y η good K).referenceHitMass s i a ≤
      (Nat.ceil ((r : ℝ) / t) : ℝ) *
        (2 / Real.sqrt (ActiveSourceModel.mean d.factors.P₀ Y)) :=
  mergedFieldReferenceAtomWithCap d r C hr Y η good K (by positivity)
    (poisson_mass_le_two_div_sqrt hμ)

#print axioms mergedListReferenceSumLe
#print axioms mergedFieldReferenceAtomWithCap
#print axioms mergedFieldReferenceAtom
end LambertDigits.Foundations.Analytic

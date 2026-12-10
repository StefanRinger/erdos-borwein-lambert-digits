import LambertDigits.Foundations.Analytic.MergedSupportLoss

/-! original initial averaging and the actual merged support mean.
Provenance: field-to-coupling expectation rearrangement follows
LambertDigits.Arithmetic.Model/IntensityLowerValue.lean, LambertDigits.Arithmetic.Model.PaperArray.kernel_field_b_eq, but uses the existing
LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField.field_expectation. Initial averaging follows
LambertDigits.NumberFields.Galois/ResonanceFTargetBound.lean, LambertDigits.NumberFields.Galois.PartiallyActiveClassField.f_target_loss, with support weights and
the unchanged canonical good-class predicate. The source-label sum
rearrangement follows LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField.field_b_le_density_error.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The original initial-class average of all pre-deletion support incidences. -/
def mergedSupportSourceMean (C : ℕ) (Y η : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d C Y η s

/-- Paper: eq:arith-merged-mean (Equation B.49), the exact merged-field
intensity is the original coupled expected hit count divided by J. -/
theorem mergedFieldMeanEq (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    (field d r C Y η good K).b =
      (∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => hitsSum (coupledPath d r C Y η good s nz))) /
          LambertDigits.Additive.Model.TameParameters.J C Y η := by
  unfold ReadField.b
  congr 1
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  calc
    (∑ a, (field d r C Y η good K).expectation s (fun x => ReadField.hits x a)) =
        (field d r C Y η good K).expectation s hitsSum := by
      unfold ReadField.expectation
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum]
      congr 1
      unfold hitsSum
      rw [← ReadField.sum_hits_eq_sum_card, Nat.cast_sum]
    _ = _ := field_expectation d r C Y η good K s hitsSum

/-- Paper: eq:arith-merged-mean (Equation B.49), after original initial
averaging the canonical merged support deficit is bounded by the already
controlled original unmarked deficit. -/
theorem mergedFieldMeanLoss (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    0 ≤ mergedSupportSourceMean d C Y η / LambertDigits.Additive.Model.TameParameters.J C Y η -
      (field d r C Y η (goodClass C Y) K).b ∧
    mergedSupportSourceMean d C Y η / LambertDigits.Additive.Model.TameParameters.J C Y η -
      (field d r C Y η (goodClass C Y) K).b ≤
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - PartiallyActiveField.hitMean d r C Y η K) /
        LambertDigits.Additive.Model.TameParameters.J C Y η := by
  have hpoint (s : Fin (Q Y)) :=
    mergedCoupledSupportLoss d r C hr Y η (goodClass C Y) s (K s)
  have h0 := sum_nonneg (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_nonneg (initial_weight_nonneg Y s) (hpoint s).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left (hpoint s).2 (initial_weight_nonneg Y s))
  simp only [mul_sub, sum_sub_distrib] at h0 h1
  have hconst : (∑ s : Fin (Q Y),
      initialWeight Y s * (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =
        LambertDigits.Additive.Model.TameParameters.I C Y η := by
    rw [← sum_mul, initial_weight_sum, one_mul]
  rw [hconst] at h1
  change 0 ≤ mergedSupportSourceMean d C Y η -
    ∑ s, initialWeight Y s * (K s).law.mean
      (fun nz => hitsSum (coupledPath d r C Y η (goodClass C Y) s nz)) at h0
  change mergedSupportSourceMean d C Y η -
    (∑ s, initialWeight Y s * (K s).law.mean
      (fun nz => hitsSum (coupledPath d r C Y η (goodClass C Y) s nz))) ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - PartiallyActiveField.hitMean d r C Y η K at h1
  simp only [mergedFieldMeanEq, ← sub_div]
  exact ⟨div_nonneg h0 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)⟩

/-- Paper: eq:arith-merged-mean (Equation B.49), the pre-deletion mean
is the sum of the actual uniformly averaged local support labels. -/
theorem mergedSupportSourceMeanEq (C : ℕ) (Y η : ℝ)
    (haQ : ∀ a ∈ words Y η, a ∣ Q Y) :
    mergedSupportSourceMean d C Y η =
      ∑ dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y),
        d.initialClippedSupportMean Y dj.1 dj.2 := by
  simp only [mergedSupportSourceMean, sourceWeightSum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro dj hdj
  have ha := (mem_product.mp hdj).1
  exact sourceWeight_initialMean d Y (dilations_pos ha) (haQ _ ha) dj.2

/-- Paper: eq:arith-merged-mean (Equation B.49), a uniform local-support
error costs at most that error times the literal incidence count I. -/
theorem mergedSupportSourceMeanError (C : ℕ) (Y η ε : ℝ)
    (haQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hmean : ∀ a ∈ words Y η, ∀ j,
      |d.initialClippedSupportMean Y a j - d.supportDensity| ≤ ε) :
    |mergedSupportSourceMean d C Y η -
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * d.supportDensity| ≤
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * ε := by
  let A := incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
  have hcard : A.card = LambertDigits.Additive.Model.TameParameters.I C Y η := card_incidences _ _
  rw [mergedSupportSourceMeanEq d C Y η haQ]
  calc
    _ = |∑ dj ∈ A, (d.initialClippedSupportMean Y dj.1 dj.2 - d.supportDensity)| := by
      simp [sum_sub_distrib, hcard]
      rfl
    _ ≤ ∑ dj ∈ A, |d.initialClippedSupportMean Y dj.1 dj.2 - d.supportDensity| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dj ∈ A, ε :=
      sum_le_sum (fun dj hdj => hmean _ (mem_product.mp hdj).1 _)
    _ = _ := by simp [hcard]

#print axioms mergedFieldMeanEq
#print axioms mergedFieldMeanLoss
#print axioms mergedSupportSourceMeanEq
#print axioms mergedSupportSourceMeanError
end LambertDigits.Foundations.Analytic

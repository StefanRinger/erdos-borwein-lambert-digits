import LambertDigits.Rates.Parry.ConditionalCells

/-! # Exact deterministic labels on the original conditional cell measures -/
noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Parry
variable {Ω ι A : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- A pointwise constant cell label gives the exact restriction law of
its actual conditional measure, including impossible labels. -/
theorem conditionalCell_observation (μ : Measure Ω) (cell : ι → Set Ω)
    (π : ι → ℝ) (label : ι → A) (obs : Ω → A)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b})
    (hlabel : ∀ i x, x ∈ cell i → obs x = label i) (i : ι) (b : A) :
    (conditionalCell μ cell π i).restrict {x | obs x = b} =
      if label i = b then conditionalCell μ cell π i else 0 := by
  rw [conditionalCell, Measure.restrict_smul, Measure.restrict_restrict (hfiber b)]
  by_cases h : label i = b
  · rw [if_pos h]
    have heq : {x | obs x = b} ∩ cell i = cell i := by
      apply Set.inter_eq_right.mpr
      intro x hx
      exact (hlabel i x hx).trans h
    rw [heq]
  · rw [if_neg h]
    have heq : {x | obs x = b} ∩ cell i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hb, hx⟩
      exact h ((hlabel i x hx).symm.trans hb)
    rw [heq, Measure.restrict_empty, smul_zero]

end LambertDigits.Rates.Parry

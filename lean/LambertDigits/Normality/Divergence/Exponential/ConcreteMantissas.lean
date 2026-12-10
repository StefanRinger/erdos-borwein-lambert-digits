import LambertDigits.Normality.Divergence.Exponential.ConcreteCells

namespace LambertDigits.Normality.Divergence.Exponential.ModelData

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

def actualCellExponentProfile (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle) (j : ℤ) : ℤ :=
  if h : ∃ u : C.ActualCellSites Y s w angle vbar L0 c, ((u.val : ℕ) : ℤ) = j then
    C.actualCellExponent Y s w angle vbar L0 c h.choose - vbar
  else 0

/-- Paper: X:atom, the actual full-cell mantissa profile and its bounds.
-/
theorem actualCellExponentProfile_spec (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) :
    C.actualCellExponentProfile Y s w angle vbar L0 c (u.val : ℕ) =
      C.actualCellExponent Y s w angle vbar L0 c u - vbar := by
  have h : ∃ v : C.ActualCellSites Y s w angle vbar L0 c,
      ((v.val : ℕ) : ℤ) = ((u.val : ℕ) : ℤ) := ⟨u, rfl⟩
  rw [actualCellExponentProfile, dif_pos h]
  have he : h.choose = u := by
    apply Subtype.ext
    apply Subtype.ext
    exact_mod_cast h.choose_spec
  rw [he]

/-- Paper: X:atom, the actual full-cell mantissa profile and its bounds.
-/
theorem actualCellExponentProfile_abs_le (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle) (j : ℤ) :
    |C.actualCellExponentProfile Y s w angle vbar L0 c j| ≤ (L0 : ℤ) := by
  unfold actualCellExponentProfile
  split_ifs with h
  · exact (C.actualCellExponent_spec Y s w angle vbar L0 c h.choose).2
  · simp

/-- Paper: X:atom, the actual full-cell mantissa profile and its bounds.
-/
theorem actualCellMantissa_bounds (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (ha : 1 < (a : ℝ)) (c : C.ActualCell Y angle) (j : ℤ) :
    (a : ℝ) ^ (-(L0 : ℝ)) ≤
        powerMantissaValue a angle (C.actualCellExponentProfile Y s w angle vbar L0 c) j ∧
      powerMantissaValue a angle (C.actualCellExponentProfile Y s w angle vbar L0 c) j ≤
        (a : ℝ) ^ ((L0 : ℝ) + 1) := by
  have he := abs_le.mp (C.actualCellExponentProfile_abs_le Y s w angle vbar L0 c j)
  have hel : -(L0 : ℝ) ≤ (C.actualCellExponentProfile Y s w angle vbar L0 c j : ℝ) := by
    exact_mod_cast he.1
  have heu : (C.actualCellExponentProfile Y s w angle vbar L0 c j : ℝ) ≤ (L0 : ℝ) := by
    exact_mod_cast he.2
  unfold powerMantissaValue
  exact ⟨Real.rpow_le_rpow_of_exponent_le ha.le (by linarith [xi_nonneg angle j]),
    Real.rpow_le_rpow_of_exponent_le ha.le (by linarith [xi_lt_one angle j])⟩

/-- Paper: X:atom, the actual full-cell mantissa profile and its bounds.
-/
theorem actualCellMantissa_lower_pos (L0 : ℕ) (ha : 0 < (a : ℝ)) :
    0 < (a : ℝ) ^ (-(L0 : ℝ)) := Real.rpow_pos_of_pos ha _

/-- Paper: X:atom, the actual full-cell mantissa profile and its bounds.
-/
theorem actualCellIndex_in_paperCell (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (hangle : 0 < angle) (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) :
    InPaperCell angle (C.mean Y) (gridCellLower (poissonCellHeight (C.mean Y)) c.2)
      (poissonCellHeight (C.mean Y)) vbar
      (cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 +
        (C.actualCellIndex Y s w angle hangle vbar L0 c u : ℕ)) := by
  rw [← C.actualCellIndex_spec Y s w angle hangle vbar L0 c u]
  exact ((C.mem_actualCellMembers Y s w angle vbar L0 c.1 c.2 u.val).mp u.property).1

#print axioms actualCellExponentProfile_spec
#print axioms actualCellExponentProfile_abs_le
#print axioms actualCellMantissa_bounds
#print axioms actualCellIndex_in_paperCell

end
end LambertDigits.Normality.Divergence.Exponential.ModelData

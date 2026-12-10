import LambertDigits.Normality.Divergence.Exponential.CellCoveragePaper
import LambertDigits.Normality.Divergence.Exponential.PaperSelection

/-! Exact finite Fubini for the actual coupled retained-card count.
No normalization by the number of rows occurs in actualMeanPivotCount. -/
namespace LambertDigits.Normality.Divergence.Exponential
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ModelData
variable {a:ℕ} {d:MStarDataDiv a} (C:ModelData d)

def actualCellMean (Y:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (c:C.ActualCell Y angle) : ℝ :=
  uniformMean (fun s:Fin (C.Q Y)=>∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
    (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle vbar L0 k τ z.2 c:ℝ))

def actualMeanPivotCount (Y:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ) : ℝ :=
  uniformMean (fun s:Fin (C.Q Y)=>∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
    ∑r:C.Dilation Y,((C.actualPivotCounts Y s.val (C.remainder Y s.val z.1)
      angle vbar L0 k τ z.2 r:ℕ):ℝ))

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actualCellPivotCount_le_J (Y s:ℕ) (w:C.Remainder Y s)
    (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ) (x:C.Source Y) (c:C.ActualCell Y angle) :
    C.actualCellPivotCount Y s w angle vbar L0 k τ x c≤C.J Y := by
  have hh:C.actualCellPivotCount Y s w angle vbar L0 k τ x c≤
      C.actualRowPivotCount Y s w angle vbar L0 k τ x c.1 := by
    change C.actualCellPivotCount Y s w angle vbar L0 k τ x (c.1,c.2)≤
      ∑b:↥(C.actualCellNumbers Y angle),C.actualCellPivotCount Y s w angle vbar L0 k τ x (c.1,b)
    exact single_le_sum (f:=fun b:↥(C.actualCellNumbers Y angle)=>
      C.actualCellPivotCount Y s w angle vbar L0 k τ x (c.1,b))
      (fun _ _=>Nat.zero_le _) (mem_univ c.2)
  exact hh.trans (C.actualRowPivotCount_le Y s w angle vbar L0 k τ x c.1)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actual_cell_integrable (Y s:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (c:C.ActualCell Y angle) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      (C.actualCellPivotCount Y s (C.remainder Y s z.1) angle vbar L0 k τ z.2 c:ℝ)) :=
  coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
    (C.coupling_hasSum Y s hQ hN).summable _ (C.J Y)
    (fun z=>C.actualCellPivotCount_le_J Y s (C.remainder Y s z.1) angle vbar L0 k τ z.2 c)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actual_row_integrable (Y s:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (r:C.Dilation Y) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      (C.actualRowPivotCount Y s (C.remainder Y s z.1) angle vbar L0 k τ z.2 r:ℝ)) :=
  coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
    (C.coupling_hasSum Y s hQ hN).summable _ (C.J Y)
    (fun z=>C.actualRowPivotCount_le Y s (C.remainder Y s z.1) angle vbar L0 k τ z.2 r)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actual_total_integrable (Y s:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      ∑r:C.Dilation Y,((C.actualPivotCounts Y s (C.remainder Y s z.1)
        angle vbar L0 k τ z.2 r:ℕ):ℝ)) := by
  simp only [actualPivotCounts,mul_sum]
  exact summable_sum (fun r _=>C.actual_row_integrable Y s angle vbar L0 k τ r hQ hN)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actualMeanPivotCount_eq_sum_cells (Y:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    C.actualMeanPivotCount Y angle vbar L0 k τ=
      ∑r:C.Dilation Y,∑c:↥(C.actualCellNumbers Y angle),
        C.actualCellMean Y angle vbar L0 k τ (r,c) := by
  have hs (s:Fin (C.Q Y)) :
      (∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
        ∑r:C.Dilation Y,((C.actualPivotCounts Y s.val (C.remainder Y s.val z.1)
          angle vbar L0 k τ z.2 r:ℕ):ℝ))=
      ∑r:C.Dilation Y,∑c:↥(C.actualCellNumbers Y angle),
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) angle vbar L0 k τ z.2 (r,c):ℝ) := by
    simp only [actualPivotCounts,mul_sum]
    rw [Summable.tsum_finsetSum (fun r _=>C.actual_row_integrable Y s.val angle vbar L0 k τ r hQ hN)]
    apply sum_congr rfl
    intro r hr
    simp only [actualRowPivotCount,Nat.cast_sum,mul_sum]
    exact Summable.tsum_finsetSum
      (fun c _=>C.actual_cell_integrable Y s.val angle vbar L0 k τ (r,c) hQ hN)
  unfold actualMeanPivotCount
  simp_rw [hs]
  rw [uniformMean_sum]
  apply sum_congr rfl
  intro r hr
  rw [uniformMean_sum]
  rfl

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem actualCellMean_nonneg (Y:ℕ) (angle:ℝ) (vbar:ℤ) (L0 k:ℕ) (τ:ℝ)
    (c:C.ActualCell Y angle) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    0≤C.actualCellMean Y angle vbar L0 k τ c := by
  apply uniformMean_nonneg
  intro s
  exact tsum_nonneg (fun z=>mul_nonneg (C.coupling_nonneg Y s.val hQ hN z) (Nat.cast_nonneg _))

end ModelData

open ModelData
variable {a:ℕ} (d:MStarDataDiv a)

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem selectedPaperData_expectedScore (B:ℕ) (theta:ℕ→ℝ) (angle:ℝ)
    (vbar:ℕ→ℤ) (L0 k:ℕ→ℕ) (τ:ℕ→ℝ) (Y s:ℕ) :
    (selectedPaperData d B theta angle vbar L0 k τ).expectedScore Y s=
      (∑'z:ℕ×(neutralPaperData d B theta).Source Y,
        (neutralPaperData d B theta).coupling Y s z*
          ∑r:(neutralPaperData d B theta).Dilation Y,
            (((neutralPaperData d B theta).actualPivotCounts Y s
              ((neutralPaperData d B theta).remainder Y s z.1)
              angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y) := by
  unfold expectedScore score
  simp only [selectedPaperData_pivot]
  change (∑'z:ℕ×(neutralPaperData d B theta).Source Y,
    (neutralPaperData d B theta).coupling Y s z*
      ((∑r:(neutralPaperData d B theta).Dilation Y,
        (((neutralPaperData d B theta).actualPivotCounts Y s
          ((neutralPaperData d B theta).remainder Y s z.1)
          angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y)))=_
  simp_rw [← mul_assoc]
  exact tsum_mul_right

/-- Paper: lem:coverage (Lemma F.18), exact finite Fubini for the same actual coupled retained-card count.
-/
theorem selectedPaperData_meanScore (B:ℕ) (theta:ℕ→ℝ) (angle:ℝ)
    (vbar:ℕ→ℤ) (L0 k:ℕ→ℕ) (τ:ℕ→ℝ) (Y:ℕ) :
    (selectedPaperData d B theta angle vbar L0 k τ).meanScore Y=
      (neutralPaperData d B theta).actualMeanPivotCount Y angle
        (vbar Y) (L0 Y) (k Y) (τ Y)*Real.log (1/theta Y) := by
  rw [meanScore]
  simp_rw [selectedPaperData_expectedScore]
  rw [← sum_mul]
  unfold actualMeanPivotCount
  let C0:=neutralPaperData d B theta
  let F:ℕ→ℝ:=fun s=>∑'z:ℕ×C0.Source Y,C0.coupling Y s z*
    ∑r:C0.Dilation Y,((C0.actualPivotCounts Y s (C0.remainder Y s z.1)
      angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ)
  change ((∑s∈range (C0.Q Y),F s)*Real.log (1/theta Y))/(C0.Q Y:ℝ)=
    uniformMean (fun s:Fin (C0.Q Y)=>F s.val)*Real.log (1/theta Y)
  rw [uniformMean_fin_eq_range F (C0.Q Y)]
  ring

end
end LambertDigits.Normality.Divergence.Exponential

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellPivotCount_le_J
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellPivotCount_le_J

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actual_cell_integrable
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actual_cell_integrable

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actual_row_integrable
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actual_row_integrable

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actual_total_integrable
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actual_total_integrable

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualMeanPivotCount_eq_sum_cells
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualMeanPivotCount_eq_sum_cells

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellMean_nonneg
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellMean_nonneg

#check LambertDigits.Normality.Divergence.Exponential.selectedPaperData_expectedScore
#print axioms LambertDigits.Normality.Divergence.Exponential.selectedPaperData_expectedScore

#check LambertDigits.Normality.Divergence.Exponential.selectedPaperData_meanScore
#print axioms LambertDigits.Normality.Divergence.Exponential.selectedPaperData_meanScore

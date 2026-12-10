import LambertDigits.MultiValue.Model.Exponential.ActualCellCoverage
import LambertDigits.MultiValue.Model.Exponential.PaperSelection
import LambertDigits.Normality.Divergence.Exponential.OverallMean

/-! # Exact global expectation of the same selected full cards

every sum is taken under the original
arithmetic/reference coupling. No normalization by the number of rows
is included in the global selected-card count.
-/
namespace LambertDigits.MultiValue.Model.Exponential
open Finset Filter Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

def actualCellMean (Y:ℕ) (P : SelectionParameters rank)
    (c:C.ActualCell Y P) : ℝ :=
  uniformMean (fun s:Fin (C.Q Y)=>∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
    (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) P z.2 c:ℝ))

def actualMeanPivotCount (Y:ℕ) (P : SelectionParameters rank) : ℝ :=
  uniformMean (fun s:Fin (C.Q Y)=>∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
    ∑r:C.Dilation Y,((C.actualPivotCounts Y s.val (C.remainder Y s.val z.1)
      P z.2 r:ℕ):ℝ))

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actualCellPivotCount_le_J (Y s:ℕ) (w:C.Remainder Y s)
    (P : SelectionParameters rank) (x:C.Source Y) (c:C.ActualCell Y P) :
    C.actualCellPivotCount Y s w P x c≤C.J Y := by
  have hh:C.actualCellPivotCount Y s w P x c≤
      C.actualRowPivotCount Y s w P x c.1 := by
    change C.actualCellPivotCount Y s w P x (c.1,c.2)≤
      ∑b:↥(C.actualCellNumbers Y P),C.actualCellPivotCount Y s w P x (c.1,b)
    exact single_le_sum (f:=fun b:↥(C.actualCellNumbers Y P)=>
      C.actualCellPivotCount Y s w P x (c.1,b))
      (fun _ _=>Nat.zero_le _) (mem_univ c.2)
  exact hh.trans (C.actualRowPivotCount_le Y s w P x c.1)

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actual_cell_integrable (Y s:ℕ) (P : SelectionParameters rank)
    (c:C.ActualCell Y P) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      (C.actualCellPivotCount Y s (C.remainder Y s z.1) P z.2 c:ℝ)) :=
  coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
    (C.coupling_hasSum Y s hQ hN).summable _ (C.J Y)
    (fun z=>C.actualCellPivotCount_le_J Y s (C.remainder Y s z.1) P z.2 c)

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actual_row_integrable (Y s:ℕ) (P : SelectionParameters rank)
    (r:C.Dilation Y) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      (C.actualRowPivotCount Y s (C.remainder Y s z.1) P z.2 r:ℝ)) :=
  coverage_summable_bounded_nat (C.coupling_nonneg Y s hQ hN)
    (C.coupling_hasSum Y s hQ hN).summable _ (C.J Y)
    (fun z=>C.actualRowPivotCount_le Y s (C.remainder Y s z.1) P z.2 r)

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actual_total_integrable (Y s:ℕ) (P : SelectionParameters rank)
    (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    Summable (fun z:ℕ×C.Source Y=>C.coupling Y s z*
      ∑r:C.Dilation Y,((C.actualPivotCounts Y s (C.remainder Y s z.1)
        P z.2 r:ℕ):ℝ)) := by
  simp only [actualPivotCounts,mul_sum]
  exact summable_sum (fun r _=>C.actual_row_integrable Y s P r hQ hN)

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actualMeanPivotCount_eq_sum_cells (Y:ℕ) (P : SelectionParameters rank)
    (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    C.actualMeanPivotCount Y P=
      ∑r:C.Dilation Y,∑c:↥(C.actualCellNumbers Y P),
        C.actualCellMean Y P (r,c) := by
  have hs (s:Fin (C.Q Y)) :
      (∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
        ∑r:C.Dilation Y,((C.actualPivotCounts Y s.val (C.remainder Y s.val z.1)
          P z.2 r:ℕ):ℝ))=
      ∑r:C.Dilation Y,∑c:↥(C.actualCellNumbers Y P),
        ∑'z:ℕ×C.Source Y,C.coupling Y s.val z*
          (C.actualCellPivotCount Y s.val (C.remainder Y s.val z.1) P z.2 (r,c):ℝ) := by
    simp only [actualPivotCounts,mul_sum]
    rw [Summable.tsum_finsetSum (fun r _=>C.actual_row_integrable Y s.val P r hQ hN)]
    apply sum_congr rfl
    intro r hr
    simp only [actualRowPivotCount,Nat.cast_sum,mul_sum]
    exact Summable.tsum_finsetSum
      (fun c _=>C.actual_cell_integrable Y s.val P (r,c) hQ hN)
  unfold actualMeanPivotCount
  simp_rw [hs]
  rw [uniformMean_sum]
  apply sum_congr rfl
  intro r hr
  rw [uniformMean_sum]
  rfl

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem actualCellMean_nonneg (Y:ℕ) (P : SelectionParameters rank)
    (c:C.ActualCell Y P) (hQ:0<C.Q Y) (hN:2*C.Q Y≤C.scale Y) :
    0≤C.actualCellMean Y P c := by
  apply uniformMean_nonneg
  intro s
  exact tsum_nonneg (fun z=>mul_nonneg (C.coupling_nonneg Y s.val hQ hN z) (Nat.cast_nonneg _))

end ModelData

open ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem selectedPaperData_expectedScore (B:ℕ) (theta:ℕ→ℝ) (P : ℕ → SelectionParameters rank) (Y s:ℕ) :
    (selectedPaperData d B theta P).expectedScore Y s=
      (∑'z:ℕ×(neutralPaperData d B theta).Source Y,
        (neutralPaperData d B theta).coupling Y s z*
          ∑r:(neutralPaperData d B theta).Dilation Y,
            (((neutralPaperData d B theta).actualPivotCounts Y s
              ((neutralPaperData d B theta).remainder Y s z.1)
              (P Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y) := by
  unfold expectedScore score
  simp only [selectedPaperData_pivot]
  change (∑'z:ℕ×(neutralPaperData d B theta).Source Y,
    (neutralPaperData d B theta).coupling Y s z*
      ((∑r:(neutralPaperData d B theta).Dilation Y,
        (((neutralPaperData d B theta).actualPivotCounts Y s
          ((neutralPaperData d B theta).remainder Y s z.1)
          (P Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y)))=_
  simp_rw [← mul_assoc]
  exact tsum_mul_right

/-- exact finite Fubini for the same coupled full-card count.
-/
theorem selectedPaperData_meanScore (B:ℕ) (theta:ℕ→ℝ) (P : ℕ → SelectionParameters rank) (Y:ℕ) :
    (selectedPaperData d B theta P).meanScore Y=
      (neutralPaperData d B theta).actualMeanPivotCount Y (P Y)*Real.log (1/theta Y) := by
  rw [meanScore]
  simp_rw [selectedPaperData_expectedScore]
  rw [← sum_mul]
  unfold actualMeanPivotCount
  let C0:=neutralPaperData d B theta
  let F:ℕ→ℝ:=fun s=>∑'z:ℕ×C0.Source Y,C0.coupling Y s z*
    ∑r:C0.Dilation Y,((C0.actualPivotCounts Y s (C0.remainder Y s z.1)
      (P Y) z.2 r:ℕ):ℝ)
  change ((∑s∈range (C0.Q Y),F s)*Real.log (1/theta Y))/(C0.Q Y:ℝ)=
    uniformMean (fun s:Fin (C0.Q Y)=>F s.val)*Real.log (1/theta Y)
  rw [uniformMean_fin_eq_range F (C0.Q Y)]
  ring

end
end LambertDigits.MultiValue.Model.Exponential

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellPivotCount_le_J
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellPivotCount_le_J

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actual_cell_integrable
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actual_cell_integrable

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actual_row_integrable
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actual_row_integrable

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actual_total_integrable
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actual_total_integrable

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualMeanPivotCount_eq_sum_cells
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualMeanPivotCount_eq_sum_cells

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellMean_nonneg
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellMean_nonneg

#check LambertDigits.MultiValue.Model.Exponential.selectedPaperData_expectedScore
#print axioms LambertDigits.MultiValue.Model.Exponential.selectedPaperData_expectedScore

#check LambertDigits.MultiValue.Model.Exponential.selectedPaperData_meanScore
#print axioms LambertDigits.MultiValue.Model.Exponential.selectedPaperData_meanScore

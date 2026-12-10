import LambertDigits.Rates.ArithmeticData
import LambertDigits.Normality.Divergence.Exponential.OverallMean

/-! The selected source score is exactly its original retained-card count. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse LambertDigits.Averages
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.ModelData
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)

/-- Exact Fubini for the original coupled retained-card score. -/
theorem selectedData_expectedScore (B:ℕ) (theta:ℕ→ℝ) (angle:ℝ)
    (vbar:ℕ→ℤ) (L0 k:ℕ→ℕ) (τ:ℕ→ℝ) (Y s:ℕ) :
    (selectedData d B theta angle vbar L0 k τ).expectedScore Y s=
      (∑'z:ℕ×(neutralData d B theta).Source Y,
        (neutralData d B theta).coupling Y s z*
          ∑r:(neutralData d B theta).Dilation Y,
            (((neutralData d B theta).actualPivotCounts Y s
              ((neutralData d B theta).remainder Y s z.1)
              angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y) := by
  unfold expectedScore score
  change (∑'z:ℕ×(neutralData d B theta).Source Y,
    (neutralData d B theta).coupling Y s z*
      ((∑r:(neutralData d B theta).Dilation Y,
        (((neutralData d B theta).actualPivotCounts Y s
          ((neutralData d B theta).remainder Y s z.1)
          angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ))*Real.log (1/theta Y)))=_
  simp_rw [← mul_assoc]
  exact tsum_mul_right

/-- Exact Fubini for the original coupled retained-card score. -/
theorem selectedData_meanScore (B:ℕ) (theta:ℕ→ℝ) (angle:ℝ)
    (vbar:ℕ→ℤ) (L0 k:ℕ→ℕ) (τ:ℕ→ℝ) (Y:ℕ) :
    (selectedData d B theta angle vbar L0 k τ).meanScore Y=
      (neutralData d B theta).actualMeanPivotCount Y angle
        (vbar Y) (L0 Y) (k Y) (τ Y)*Real.log (1/theta Y) := by
  rw [meanScore]
  simp_rw [selectedData_expectedScore]
  rw [← sum_mul]
  unfold actualMeanPivotCount
  let C0:=neutralData d B theta
  let F:ℕ→ℝ:=fun s=>∑'z:ℕ×C0.Source Y,C0.coupling Y s z*
    ∑r:C0.Dilation Y,((C0.actualPivotCounts Y s (C0.remainder Y s z.1)
      angle (vbar Y) (L0 Y) (k Y) (τ Y) z.2 r:ℕ):ℝ)
  change ((∑s∈range (C0.Q Y),F s)*Real.log (1/theta Y))/(C0.Q Y:ℝ)=
    uniformMean (fun s:Fin (C0.Q Y)=>F s.val)*Real.log (1/theta Y)
  rw [uniformMean_fin_eq_range F (C0.Q Y)]
  ring

end LambertDigits.Rates.Arithmetic

#print axioms LambertDigits.Rates.Arithmetic.selectedData_meanScore

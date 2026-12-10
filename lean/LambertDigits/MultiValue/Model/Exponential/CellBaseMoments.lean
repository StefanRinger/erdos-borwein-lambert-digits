import LambertDigits.MultiValue.Model.Exponential.CellWindowCounting
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughSupply

/-! # Exact roughness moments of the actual multi-value cell bases

the base sets are the literal arithmetic rough
positions in the same complete-mean windows used for cards and atoms.
Their first and second moments follow from the existing CRT calculation.
-/
namespace LambertDigits.MultiValue.Model.Exponential
open Finset Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
noncomputable section

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- actual cell-base roughness moments for the complete mean.
-/
theorem actualCellBase_card_eq_actualRoughCount (Y s:ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y P) (r:C.Dilation Y) :
    ((C.actualCellBase Y s P r k).card:ℝ)=
      (actualRoughCount (C.D Y) r
        (cellWindowStart P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k).toNat
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k) s:ℝ) := by
  rw [C.actualCellBase_card_eq_range_sum Y s P k hangle htotal hH hLJ hk r,
    actualRoughCount_cast]
  simp only [Nat.add_assoc]

/-- actual cell-base roughness moments for the complete mean.
-/
theorem actualCellBase_mean (Y:ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y P) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y) :
    uniformMean (fun s:Fin (C.Q Y)=>((C.actualCellBase Y s.val P r k).card:ℝ))=
      (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k:ℝ)*
        roughDensity (C.D Y) := by
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ P k hangle htotal hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_mean hr hQ hdiv _ _

/-- actual cell-base roughness moments for the complete mean.
-/
theorem actualCellBase_variance (Y:ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y P) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y) :
    let K:=cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k
    uniformMean (fun s:Fin (C.Q Y)=>
      ((C.actualCellBase Y s.val P r k).card-(K:ℝ)*roughDensity (C.D Y))^2)≤
        (K:ℝ)*roughDensity (C.D Y) := by
  dsimp only
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ P k hangle htotal hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_variance hr hQ hdiv _ _

/-- actual cell-base roughness moments for the complete mean.
-/
theorem actualCellBase_shortage (Y:ℕ) (P : CellParameters rank) (k : ℤ)
    (hangle : 0 < P.angle) (htotal : 0 ≤ P.totalMean (C.mean Y))
    (hH : 0 < P.H) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y P) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y)
    (hK:0<cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k) :
    let K:=cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H k
    uniformMean (fun s:Fin (C.Q Y)=>if ((C.actualCellBase Y s.val P r k).card:ℝ)<
      (3/5:ℝ)*(K:ℝ)*roughDensity (C.D Y) then (1:ℝ) else 0)≤
        7/((K:ℝ)*roughDensity (C.D Y)) := by
  dsimp only
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ P k hangle htotal hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_three_fifths_probability hr hQ hdiv _ hK

end ModelData
end
end LambertDigits.MultiValue.Model.Exponential

#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_card_eq_actualRoughCount
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_card_eq_actualRoughCount
#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_mean
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_mean
#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_variance
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_variance
#check LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_shortage
#print axioms LambertDigits.MultiValue.Model.Exponential.ModelData.actualCellBase_shortage

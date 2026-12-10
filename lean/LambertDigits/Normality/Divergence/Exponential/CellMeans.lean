import LambertDigits.Normality.Divergence.Exponential.WindowCounting
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughSupply

/-! The actual base sets of a paper cell have the exact arithmetic
roughness moments. The consecutive window and the ceiling shift are
those of the actual model; no independent roughness surrogate occurs. -/
namespace LambertDigits.Normality.Divergence.Exponential
open Finset Real LambertDigits.Averages LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
noncomputable section

namespace ModelData
variable {a:ℕ} {d:MStarDataDiv a} (C:ModelData d)

/-- Paper: lem:coverage (Lemma F.18), the actual cell-base roughness moments.
-/
theorem actualCellBase_card_eq_actualRoughCount (Y s:ℕ) (angle:ℝ) (vbar k:ℤ)
    (hangle:0<angle) (hv₀:0≤vbar) (hvμ:(vbar:ℝ)<C.mean Y)
    (hH:0<poissonCellHeight (C.mean Y)) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y angle) (r:C.Dilation Y) :
    ((C.actualCellBase Y s angle vbar r k).card:ℝ)=
      (actualRoughCount (C.D Y) r
        (cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k).toNat
        (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k) s:ℝ) := by
  rw [C.actualCellBase_card_eq_range_sum Y s angle vbar k hangle hv₀ hvμ hH hLJ hk r,
    actualRoughCount_cast]
  simp only [Nat.add_assoc]

/-- Paper: lem:coverage (Lemma F.18), the actual cell-base roughness moments.
-/
theorem actualCellBase_mean (Y:ℕ) (angle:ℝ) (vbar k:ℤ)
    (hangle:0<angle) (hv₀:0≤vbar) (hvμ:(vbar:ℝ)<C.mean Y)
    (hH:0<poissonCellHeight (C.mean Y)) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y angle) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y) :
    uniformMean (fun s:Fin (C.Q Y)=>((C.actualCellBase Y s.val angle vbar r k).card:ℝ))=
      (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k:ℝ)*
        roughDensity (C.D Y) := by
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ angle vbar k hangle hv₀ hvμ hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_mean hr hQ hdiv _ _

/-- Paper: lem:coverage (Lemma F.18), the actual cell-base roughness moments.
-/
theorem actualCellBase_variance (Y:ℕ) (angle:ℝ) (vbar k:ℤ)
    (hangle:0<angle) (hv₀:0≤vbar) (hvμ:(vbar:ℝ)<C.mean Y)
    (hH:0<poissonCellHeight (C.mean Y)) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y angle) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y) :
    let K:=cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k
    uniformMean (fun s:Fin (C.Q Y)=>
      ((C.actualCellBase Y s.val angle vbar r k).card-(K:ℝ)*roughDensity (C.D Y))^2)≤
        (K:ℝ)*roughDensity (C.D Y) := by
  dsimp only
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ angle vbar k hangle hv₀ hvμ hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_variance hr hQ hdiv _ _

/-- Paper: lem:coverage (Lemma F.18), the actual cell-base roughness moments.
-/
theorem actualCellBase_shortage (Y:ℕ) (angle:ℝ) (vbar k:ℤ)
    (hangle:0<angle) (hv₀:0≤vbar) (hvμ:(vbar:ℝ)<C.mean Y)
    (hH:0<poissonCellHeight (C.mean Y)) (hLJ:C.L Y≤C.J Y)
    (hk:k∈C.actualCellNumbers Y angle) (r:C.Dilation Y)
    (hQ:0<C.Q Y) (hdiv:(r:ℕ)*roughPeriod (C.D Y)∣C.Q Y)
    (hK:0<cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k) :
    let K:=cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) k
    uniformMean (fun s:Fin (C.Q Y)=>if ((C.actualCellBase Y s.val angle vbar r k).card:ℝ)<
      (3/5:ℝ)*(K:ℝ)*roughDensity (C.D Y) then (1:ℝ) else 0)≤
        7/((K:ℝ)*roughDensity (C.D Y)) := by
  dsimp only
  simp_rw [C.actualCellBase_card_eq_actualRoughCount Y _ angle vbar k hangle hv₀ hvμ hH hLJ hk r]
  have hr:0<(r:ℕ) := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp r.property).1
  exact actual_rough_count_three_fifths_probability hr hQ hdiv _ hK

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential

#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_card_eq_actualRoughCount
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_card_eq_actualRoughCount
#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_mean
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_mean
#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_variance
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_variance
#check LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_shortage
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.actualCellBase_shortage

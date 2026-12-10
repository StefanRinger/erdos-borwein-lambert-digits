import LambertDigits.Pisot.Geometry.Definitions
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of the actual greedy expansion

All statements concern the functions and cylinders defined in `LambertDigits.Pisot.Geometry.Definitions`.
The beta transformation is used on its stated domain `ℝ`; no replacement
coding or alternative normality predicate is introduced. In particular,
the cylinder in the Parry-measure formula is a measurable subset of `ℝ`.
-/

open MeasureTheory

namespace LambertDigits.Pisot.Geometry

/-- The actual beta transformation is measurable on the real line. -/
theorem measurable_betaMap (β : ℝ) : Measurable (betaMap β) := by
  change Measurable (fun x : ℝ => Int.fract (β * x))
  exact (measurable_const.mul measurable_id).fract

/-- Every finite iterate of the actual beta transformation is measurable. -/
theorem measurable_betaMap_iterate (β : ℝ) (n : ℕ) :
    Measurable ((betaMap β)^[n]) :=
  (measurable_betaMap β).iterate n

/-- Each actual greedy digit, with values in `ℕ`, is measurable. -/
theorem measurable_greedyDigit (β : ℝ) (n : ℕ) :
    Measurable (fun x : ℝ => greedyDigit β x n) := by
  change Measurable (fun x : ℝ => ⌊β * ((betaMap β)^[n] x)⌋₊)
  exact (measurable_const.mul (measurable_betaMap_iterate β n)).nat_floor

/-- The entire greedy digit sequence is measurable for the product
measurable space on `ℕ → ℕ`. -/
theorem measurable_greedyDigits (β : ℝ) :
    Measurable (greedyDigit β) :=
  Measurable.of_eval (measurable_greedyDigit β)

/-- Every finite word of actual greedy digits is measurable. -/
theorem measurable_greedyWord (β : ℝ) (r n : ℕ) :
    Measurable (fun x : ℝ => greedyWord β x r n) := by
  exact Measurable.of_eval fun i => measurable_greedyDigit β (n + i)

/-- The set of starting points with a prescribed actual greedy word is
measurable, before restricting to the unit interval. -/
theorem measurableSet_greedyWord_eq (β : ℝ) (r n : ℕ) (w : Fin r → ℕ) :
    MeasurableSet {x : ℝ | greedyWord β x r n = w} :=
  measurableSet_eq_fun (measurable_greedyWord β r n) measurable_const

/-- The actual greedy cylinders used to define Parry genericity are
measurable subsets of the real line. -/
theorem measurableSet_greedyCylinder (β : ℝ) (r : ℕ) (w : Fin r → ℕ) :
    MeasurableSet (greedyCylinder β r w) := by
  change MeasurableSet (Set.Ico (0 : ℝ) 1 ∩
    {x : ℝ | greedyWord β x r 0 = w})
  exact measurableSet_Ico.inter (measurableSet_greedyWord_eq β r 0 w)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.measurable_betaMap
#print axioms LambertDigits.Pisot.Geometry.measurable_betaMap_iterate
#print axioms LambertDigits.Pisot.Geometry.measurable_greedyDigit
#print axioms LambertDigits.Pisot.Geometry.measurable_greedyDigits
#print axioms LambertDigits.Pisot.Geometry.measurable_greedyWord
#print axioms LambertDigits.Pisot.Geometry.measurableSet_greedyWord_eq
#print axioms LambertDigits.Pisot.Geometry.measurableSet_greedyCylinder

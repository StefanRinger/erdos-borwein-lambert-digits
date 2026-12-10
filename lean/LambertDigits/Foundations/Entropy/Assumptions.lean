import LambertDigits.Foundations.Entropy.FrameworkData
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! These definitions are predicates. Inputs are explicit theorem hypotheses. The general entropy passage is proved
as a theorem. This declaration does not establish a concrete framework instance for
the example. The independent normality endpoint does not use that instance.
-/

noncomputable section
open MeasureTheory

namespace LambertDigits.Foundations.Entropy

/-- The still missing construction of the complete arithmetic framework
instance. The sequence being read consists of the actual
binary digits of the real omega series.
-/
def exampleFrameworkInput : Prop :=
  ∃ F : FrameworkData PUnit.{1},
    F.Assumptions (Measure.dirac PUnit.unit) Set.univ ∧
    (∀ θ, F.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt 2
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ) ^ n)) ∧
    F.h = Real.logb 2 2

end LambertDigits.Foundations.Entropy

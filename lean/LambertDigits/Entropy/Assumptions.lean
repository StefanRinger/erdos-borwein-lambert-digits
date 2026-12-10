import LambertDigits.Pisot.Transfer.Basis
import LambertDigits.Pisot.Transfer.CubeMassEntropy
import LambertDigits.Pisot.Transfer.WeakTorusMean

/-! # The maximal-entropy conclusion actually used

The propositions in this module are explicit theorem parameters. None is declared proved here. The stronger deficit
form explicitly records units in bits and an error independent of block length.
-/

namespace LambertDigits.Entropy

/-- An invariant law with full averaged block entropy for one fixed
positive cube width is Haar. No bound over all widths or all individual
shifts is part of this contract. -/
def mmeFlat : Prop :=
  ∀ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ),
    LambertDigits.Pisot.Transfer.IsPisotMatrix A β →
    ∀ (J : ℕ) (hJ : 0 < J)
      (ν : MeasureTheory.ProbabilityMeasure (UnitAddTorus (Fin q))),
      MeasureTheory.MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q)))
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q))) →
      (∀ r : ℕ, 1 ≤ r → Real.logb 2 β ≤
        LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν r / (r : ℝ)) →
      ν = LambertDigits.Pisot.Transfer.haarLaw q

def mmeFlatWithDeficit : Prop :=
  ∀ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ),
    LambertDigits.Pisot.Transfer.IsPisotMatrix A β →
    ∀ (J : ℕ) (hJ : 0 < J)
      (ν : MeasureTheory.ProbabilityMeasure (UnitAddTorus (Fin q))),
      MeasureTheory.MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q)))
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q))) →
      (∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) * Real.logb 2 β - C ≤
          LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν r) →
      ν = LambertDigits.Pisot.Transfer.haarLaw q

end LambertDigits.Entropy

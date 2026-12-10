import LambertDigits.Pisot.Geometry.Assumptions
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open MeasureTheory

/-! # The two exact directions of Bertrand--Mathis

These propositions use the full-expansion convention. Their proofs are
provided separately. The classical ACIP proposition is also proved separately.
-/

namespace LambertDigits.Pisot.Parry

/-- Classical beta-transformation input (Rényi 1957; Parry 1960): the actual
    Parry measure is the only absolutely continuous invariant probability.
    This statement is for every real beta greater than one and mentions
    neither Pisot numbers nor torus orbits. It is kept separate from the two
    Bertrand--Mathis goals; a proof of it removes the corresponding input. -/
def parryUniqueACIP : Prop :=
  ∀ β : ℝ, 1 < β → ∀ μ : MeasureTheory.Measure ℝ,
    MeasureTheory.IsProbabilityMeasure μ →
    μ ≪ MeasureTheory.volume →
    MeasureTheory.MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) μ μ →
    μ = LambertDigits.Pisot.Geometry.parryMeasure β

/-- Directional target: Haar genericity of the consecutive power orbit implies full
    greedy Parry normality, for every noninteger Pisot base and every real input. -/
def bmGenericToNormal : Prop :=
  ∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β → ∀ t : ℝ,
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) →
    LambertDigits.Pisot.Geometry.IsBetaNormal β t

/-- Directional target: Full greedy Parry normality implies Haar genericity of the
    consecutive power orbit, for every noninteger Pisot base and real input. -/
def bmNormalToGeneric : Prop :=
  ∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β → ∀ t : ℝ,
    LambertDigits.Pisot.Geometry.IsBetaNormal β t →
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β))

end LambertDigits.Pisot.Parry

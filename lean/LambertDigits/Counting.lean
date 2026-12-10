import LambertDigits.PartialPureRawData
import LambertDigits.CountingVocabulary

/-! # The arithmetic counting interface

This file assembles the marked law and both
unmarked additive signs without adding an upper-pair assumption to any lower bound.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- Packaged-data form of Proposition 3.3 (prop:arith-interface). Original marked heights and both
separate tame additive signs satisfy the collision and void lower bounds and
the conditional joint Poisson laws on every prescribed real scale set. -/
theorem arithmetic_counting_interface_packaged :
    (∀ {c t : ℕ} (d : PartialPureData c t) (r : ℕ),
      0 < r → arithmeticCountingConclusion d r) ∧
    (∀ {f : ℕ → ℕ}, PrimeUnitAdditive f → isTameAdditive f →
      tameCountingConclusion f) := by
  refine ⟨@LambertDigits.Distribution.arithmeticCountingInterface, ?_⟩
  intro f hf htame
  obtain ⟨C, hC, hbound⟩ := htame
  have htame' : isTameAdditive f := ⟨C, hC, hbound⟩
  refine ⟨?_, LambertDigits.Distribution.tamePlusCumulativeLiminf hf, ?_, ?_,
    LambertDigits.Distribution.tamePlusVoidLower hf htame', ?_⟩
  · intro η hη hηhalf ε hε
    exact (LambertDigits.Distribution.tamePlusCollisionMeanLower hf htame' η hη hηhalf ε hε).and
      (LambertDigits.Distribution.tameMinusCollisionMeanLower f hf C hC hbound η hη hηhalf ε hε)
  · 
    apply LambertDigits.Pairs.Arithmetic.realLiminfLowerOfEpsilon
    intro ε hε
    filter_upwards [LambertDigits.Distribution.tameMinusCumulativeLower f hf C hC hbound ε hε,
      eventually_gt_atTop (0 : ℝ)] with X hX hpos
    exact (le_div_iff₀ hpos).mpr hX
  · intro Ys
    exact ⟨fun h => LambertDigits.Distribution.tamePlusJointOnScales hf htame' Ys h,
      fun h => LambertDigits.Distribution.tameMinusJointOnScales hf htame' Ys h,
      fun h => LambertDigits.Distribution.tamePlusJointOfSignedUpper hf htame' Ys h,
      fun h => LambertDigits.Distribution.tameMinusJointOfSignedUpper hf htame' Ys h⟩
  · exact ⟨fun ε hε => LambertDigits.Distribution.tameMinusDyadicNonvalues f hf C hC hbound ε hε,
      fun ε hε => LambertDigits.Distribution.tameMinusNaturalNonvalues f hf C hC hbound ε hε⟩

/-- Proposition 3.3 (prop:arith-interface). Original marked heights and both
separate tame additive signs satisfy the collision and void lower bounds and
the conditional joint Poisson laws on every prescribed real scale set.
The partial data are the raw assumptions of Definition and `eq:partial-data`; the constructor derives all exponential witnesses.
-/
theorem arithmetic_counting_interface :
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r : ℕ),
      0 < r → arithmeticCountingConclusion d.toPartialPureData r) ∧
    (∀ {f : ℕ → ℕ}, PrimeUnitAdditive f → isTameAdditive f →
      tameCountingConclusion f) := by
  constructor
  · intro c t d r hr
    exact arithmetic_counting_interface_packaged.1 d.toPartialPureData r hr
  · exact arithmetic_counting_interface_packaged.2

end LambertDigits

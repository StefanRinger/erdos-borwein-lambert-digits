import LambertDigits.ApplicationsVocabulary

/-! # Vocabulary for full support and the complete ideal-series laws -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal ENNReal NumberField
universe u
namespace LambertDigits

/-- The open arc obtained by projecting (a,a+length) to the unit circle.
-/
abbrev openCircleArc := LambertDigits.Foundations.Analytic.openCircleArc

/-- The canonical law of a countable independent Poisson circle sum
with the prescribed coordinate rates and jumps.
-/
abbrev poissonCircleLaw := @LambertDigits.Binary.poissonCircleLaw

/-- The finite minimum of the Poisson atom probabilities for 0<=k<=K.
-/
abbrev poissonAtomMinimum := LambertDigits.Foundations.Analytic.poissonAtomMinimum

/-- The reflected pure cylinder mass for a word of length L and code v
in an original position phase.
-/
abbrev pureWordMass {c r t : ℕ} (d : PureLocalFactors c t) (ψ L v : ℕ) : ℝ :=
  (((signedCircleLaw (integerSeries (c ^ r) (pureCoefficients d))
    (pureModelLaw (r := r) (pureFactorization d) ψ))
    (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
      (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)

/-- The actual ideal-divisor coefficient g_K(n).
-/
abbrev idealDivisorCoefficient := @LambertDigits.Applications.Classical.idealDivisorCount

/-- The natural density of the actual ternary unit mark of g_K.
-/
abbrev quadraticUnitDensity := @LambertDigits.Partial.quadraticUnitDensity

/-- The unreflected cylinder mass of the actual quadratic Poisson law.
-/
abbrev quadraticModelWordMass := @LambertDigits.Partial.quadraticWordMass

end LambertDigits

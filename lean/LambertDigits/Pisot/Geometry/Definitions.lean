import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Logic.Function.Iterate

/-! # The paper's full greedy expansion and Parry normality

The radix point is placed after first scaling `|t|` into `[0,1)`. In particular,
the definition does not replace a nonintegral-base expansion by an expansion of
`Int.fract t`. The Parry measure is the normalized sum of restricted Lebesgue
measures from Parry's density formula, including its index-zero summand.

Paper: introduction, normality convention; Section, Lemma; Appendix A.13,
`lem:parrymarkov`. The integer-base identification is in the integer-base identification module.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- A real algebraic integer greater than one whose other complex conjugates
have modulus strictly less than one. Integer Pisot numbers are included. -/
def IsPisot (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ β) = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1

/-- The ordinary integer-base condition, kept separate from the Pisot condition. -/
def IsIntegerBase (β : ℝ) : Prop := ∃ z : ℤ, β = (z : ℝ)

/-- Degree of the integral minimal polynomial. -/
def pisotDegree (β : ℝ) : ℕ := (minpoly ℤ β).natDegree

/-- The greedy beta transformation, extended to the real line. -/
def betaMap (β x : ℝ) : ℝ := Int.fract (β * x)

/-- The actual greedy digit at index `n`, starting with the first digit after
the radix point at index zero. For the full expansion its input is normalized. -/
def greedyDigit (β x : ℝ) (n : ℕ) : ℕ :=
  ⌊β * ((betaMap β)^[n] x)⌋₊

/-- A length-`r` word in the actual greedy digit sequence. -/
def greedyWord (β x : ℝ) (r n : ℕ) : Fin r → ℕ :=
  fun i => greedyDigit β x (n + i)

/-- The greedy cylinder of an actual word. Inadmissible words have empty
cylinders; no alternative interval code is substituted for the word. -/
def greedyCylinder (β : ℝ) (r : ℕ) (w : Fin r → ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico 0 1 ∧ greedyWord β x r 0 = w}

/-- The unnormalized Parry density, expressed as a sum of measures:
`sum n, beta^(-n) * 1_[0,T_beta^n(1)) dx`. -/
def parryRawMeasure (β : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal ((β ^ n)⁻¹) •
      volume.restrict (Set.Ico 0 ((betaMap β)^[n] 1))

/-- Parry's probability measure for `1 < beta`, normalized by its total mass. -/
def parryMeasure (β : ℝ) : Measure ℝ :=
  (parryRawMeasure β Set.univ)⁻¹ • parryRawMeasure β

/-- Actual overlapping word frequency in the first `N` starting positions. -/
def greedyFrequency (β x : ℝ) (r : ℕ) (w : Fin r → ℕ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun n => greedyWord β x r n = w)).card : ℝ) /
    (N : ℝ)

/-- Genericity of the actual greedy expansion for the Parry cylinder measure. -/
def GreedyGeneric (β x : ℝ) : Prop :=
  ∀ (r : ℕ) (w : Fin r → ℕ),
    Tendsto (greedyFrequency β x r w) atTop
      (𝓝 ((parryMeasure β).real (greedyCylinder β r w)))

/-- The least nonnegative power putting `|t|` strictly below the radix point.
The default branch is immaterial for every valid base `1 < beta`. -/
def normalizationExponent (β t : ℝ) : ℕ := by
  classical
  exact if h : ∃ M : ℕ, |t| < β ^ M then Nat.find h else 0

/-- The number in `[0,1)` whose expansion yields the paper's full expansion
after moving the radix point back by `normalizationExponent beta t` places. -/
def normalizedValue (β t : ℝ) : ℝ :=
  |t| / β ^ normalizationExponent β t

/-- The full greedy digit sequence, including the finite integer prefix. -/
def fullGreedyDigits (β t : ℝ) : ℕ → ℕ :=
  greedyDigit β (normalizedValue β t)

/-- Normality in the paper's precise convention: the full greedy expansion of
`|t|` is generic for the Parry measure. -/
def IsBetaNormal (β t : ℝ) : Prop :=
  1 < β ∧ GreedyGeneric β (normalizedValue β t)

end LambertDigits.Pisot.Geometry

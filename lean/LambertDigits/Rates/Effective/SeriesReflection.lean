import LambertDigits.Rates.Effective.StatisticsReflection
import LambertDigits.Normality.Divergence.ExponentialNormality

/-! # Closed irrationality input for the absolute-value rate

`thm:rate`. The existing independent-base normality theorem
discharges the sole endpoint condition in the exact finite reflection.
-/

noncomputable section
namespace LambertDigits.Rates.Effective

/-- `thm:rate`: an actual coefficient series in an independent
integer base is irrational, with no additional analytical hypothesis.
-/
theorem coefficientSeries_irrational {a B : ℕ} (hB : 2 ≤ B)
    (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) :
    Irrational (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) :=
  irrational_of_canonical_normal hB (LambertDigits.Normality.Divergence.theoremI_complete hB ⟨d, hg⟩ hind)

#print axioms coefficientSeries_irrational

end LambertDigits.Rates.Effective

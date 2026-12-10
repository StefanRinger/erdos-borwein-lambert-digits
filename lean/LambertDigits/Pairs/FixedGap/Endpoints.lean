import LambertDigits.Pairs.FixedGap.Assumptions
import LambertDigits.Pairs.FixedGap.ClassFactor
import LambertDigits.Pairs.FixedGap.ProgressionLaw
import LambertDigits.Pairs.FixedGap.RelativeMismatch
import LambertDigits.Pairs.FixedGap.PhaseDensity
import LambertDigits.Pairs.FixedGap.MarkedDyadic
import LambertDigits.Pairs.FixedGap.DyadicPrefix

/-! # Statement heads for the complete fixed-gap theorem

Lemma and the complete marked dyadic law are proved from fully active AS.
The general dyadic-to-prefix transfer is proved as well.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the literal complete head
from fully active AS, including the proved interval bounds for D. -/
theorem progressionLocalLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ W : ℕ, 1 ≤ W → W ∣ modelPeriod u →
        (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ (25 : ℕ) → ∀ s : ℤ,
          0 ≤ classFactor d b m s W u ∧ classFactor d b m s W u ≤ 1 ∧
          |(W : ℝ) * progressionMass d b m s W u -
            centralMass u * classFactor d b m s W u| ≤
              C * centralMass u * relativeErrorRate u := by
  obtain ⟨C, hC, hestimate⟩ := uniformProgressionLaw hAS d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hestimate] with u hu
  intro W hW hWQ hWbound s
  have hD := classFactorBounds d b m s u (by omega) hWQ
  exact ⟨hD.1, hD.2, hu W hW hWQ hWbound s⟩

/-- Paper: cor:single-gap (Corollary 4.7), eq:single-gap (Equation 4.6).
The natural phase density and the exact prefix asymptotic share the same
κ, and both limits run through every real scale. The only parameter is
fully active AS; all mark, phase and prefix steps are proved. -/
theorem singleGapOnEveryRealScale
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
        {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) (S : Set (ℤ × ℤ)) :
    ∃ κ : ℝ, HasPhaseDensity d b m S κ ∧
      Tendsto (normalizedPrefixCount d b m S) atTop (𝓝 κ) := by
  obtain ⟨κ, hκ, hscale⟩ := markedDyadicAssembly (uniformProgressionLaw hAS) (relativeMarkMismatch hAS) d b hb m S
  refine ⟨κ, hκ, ?_⟩
  exact dyadicPrefixTransfer (exactEvent d b m S) κ hscale

end LambertDigits.Pairs.FixedGap

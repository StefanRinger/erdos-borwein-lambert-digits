import LambertDigits.Foundations.Canonical.Resonance_Geometry.Global
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Model
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Named contracts: Section closed, optional Section separate

They are now proved by `LambertDigits.Foundations.Canonical.Resonance_Geometry.ClassesClosure` and `LambertDigits.Foundations.Canonical.Resonance_Geometry.Exceptions`, respectively, and
are not axioms or remaining assumptions. Neither contract contains the zero-block conclusion.

The optional independent-base contracts below are retained as interfaces.
Their actual instance is now fully constructed: only Baker remains in
the strongest Section endpoint. None is used by the Section proof.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

/-- Steps 3--5 and finite Jensen: the actual event Z=0, W<M₀, before X is
removed.  All window parameters and the coefficient data are explicit. -/
def classesCombination : Prop :=
  ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ d : MStarData (c ^ r), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop,
        ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
          mainTerm d t ε L - Parameter.eta L - τ ≤
            dyadicFrequency ((paperWindow c r t ε η L N).good d c r t) N

/-- Step 2: one common positive tail exponent, the literal x1--x4 union,
and the paper's numerical exception budget.  The geometry is included
explicitly while the scale lemmas are being connected. -/
def exceptionsCombination : Prop :=
  ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ d : MStarData (c ^ r), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop,
        (∀ᶠ N : ℕ in atTop,
          (paperWindow c r t ε η L N).w ≤ (paperWindow c r t ε η L N).z ∧
          ∀ p ∈ d.S₀, p ≤ (paperWindow c r t ε η L N).w) ∧
        (∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
          dyadicFrequency ((paperWindow c r t ε η L N).exceptional d t) N ≤
            Parameter.beta (c ^ t) ε (heightBudget d c) t r L + τ)

/-! ## Optional Section: retained contracts and the one remaining input

Only Baker remains a standard-theory literature input. The other contracts
have been proved for the common actual selected data and are retained for
the generic intermediate endpoints. None is asserted as an axiom, and none
contains `IsNormal` or an entropy lower bound for the true digit words.
Their definitions in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Model` use actual counts, codes and
coupling weights.
-/

/-- Baker--Wüstholz, *Logarithmic forms and group varieties*,
J. reine angew. Math. 442 (1993), 19--62, p.20; the precise two-log
specialisation stated in the manuscript. The elementary implication to
finite irrational type is proved in `LambertDigits.Resonance.Geometry.Converse.Diophantine`.
-/
abbrev bakerTwoLogarithms : Prop := Converse.BakerTwoLogs

abbrev exponentialCoefficientsIdentity {a : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) : Prop := C.coefficientsIdentity

abbrev exponentialModelApproximation {a : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) : Prop := C.modelApproximation

abbrev exponentialRemainderEntropy {a : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) (B : ℕ) : Prop := C.remainderEntropy B

/-- Local interval/word atoms at the actual full Poisson source. The
literal selected instance is proved in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomsClosure`.
-/
def exponentialLocalAtoms {a B : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) (hB : 0 < B) : Prop :=
  Converse.HasFiniteType (Converse.logRatio a B) → C.localAtoms hB

abbrev exponentialChartsCoverage {a : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) (B : ℕ) : Prop := C.chartsCoverage B

abbrev exponentialFrameworkConditions {a : ℕ} {d : MStarData a}
    (C : Converse.ExponentialData d) (B : ℕ) : Prop := C.FrameworkConditions B

/-- Elementary range of the local atom factor, proved for the literal
construction in `LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.GainScales`.
-/
def exponentialThetaRange (theta : ℕ → ℝ) : Prop :=
  ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1

end LambertDigits.Resonance.Geometry

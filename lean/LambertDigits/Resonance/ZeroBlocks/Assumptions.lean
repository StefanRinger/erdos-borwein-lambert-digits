import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Digits.Foundation.BinaryObstruction.Series

/-! # Explicit proof contracts for resonant zero blocks

Every item below is a proposition, never an axiom. The endpoint theorems use
proofs of these propositions to discharge their hypotheses.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.ZeroBlocks

/-- Full quantitative endpoint for `thm:zero`.
The proof uses the intermediate arithmetic estimate. -/
def zeroBlockInput : Prop :=
  ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ g : ℕ → ℤ, IsMStar (c ^ r) g →
      ∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
        ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
          Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
            lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L))

/-- Normality comparison with the two boundary intervals. This standard
consequence of the canonical word definition is being proved locally. -/
def normalityComparison : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ (α : ℝ), LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α →
    ∀ L : ℕ, 1 ≤ L →
      lowerFrequency (zeroEvent B α L) ≤ 2 * ((B : ℝ) ^ L)⁻¹

/-- Final elementary exponential comparison. To be discharged locally. -/
def exponentialComparison : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ d : ℝ, d < Real.log B →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      2 * ((B : ℝ) ^ L)⁻¹ < Real.exp (-(d + ε) * (L : ℝ))

/-- The divisor coefficients belong to M_2* and give the Lambert series.
Both components are proved separately in the coefficient module. -/
def lambertData : Prop :=
  IsMStar 2 (fun n => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℤ)) ∧
    ∀ B : ℕ, 2 ≤ B →
      seriesValue B (fun n => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℤ)) =
        LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B

/-- Intermediate arithmetic estimate, Steps 1--6, before
absorbing the errors. The error is measured relative to the main exponential.
This contract is stronger than the final lower bound and records exactly the
uncompleted general-coefficient arithmetic assembly.
-/
def resonanceBound : Prop :=
  ∀ (c r t : ℕ), 2 ≤ c → 1 ≤ r → 1 ≤ t →
    ∀ g : ℕ → ℤ, IsMStar (c ^ r) g →
      ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∃ err : ℕ → ℝ,
        Tendsto (fun L => err L * Real.exp ((supportDensity g + ε / 2) * (L : ℝ)))
          atTop (𝓝 0) ∧
        (∀ᶠ L : ℕ in atTop,
          A * Real.exp (-(supportDensity g + ε / 2) * (L : ℝ)) - err L ≤
            lowerFrequency (zeroEvent (c ^ t) (seriesValue (c ^ t) g) L) ∧
          ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
            A * Real.exp (-(supportDensity g + ε / 2) * (L : ℝ)) - err L ≤
              lowerFrequency (oneSidedEvent (c ^ t) (seriesValue (c ^ t) g) L)))

/-- `lem:zero:support`: genuine natural density and its representation-independent
Euler formula. This contract is separate from the quantitative resonance proof. -/
def supportDensityFormula : Prop :=
  ∀ (a : ℕ) (g : ℕ → ℤ), IsMStar a g →
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) ∧
    0 < supportDensity g ∧
    ∀ d : MStarData a, (∀ n : ℕ, 0 < n → g n = d.coeff n) →
      supportDensity g = eulerSupportDensity d

/-- The Lambert endpoint contract. -/
def lambertResonanceInput : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (2 ^ t) (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (2 ^ t))

/-- The base-four case of the Lambert resonance argument. -/
def lambertFourInput : Prop :=
  ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 4 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4)

end LambertDigits.Resonance.ZeroBlocks

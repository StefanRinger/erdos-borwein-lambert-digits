import LambertDigits.Collision.Foundations
import LambertDigits.Foundations.Canonical.Collision.ScalesBasis
import LambertDigits.Collision.LowFrequencyDefinition
import LambertDigits.Collision.LowFrequencyTauDefinition

/-! # Literature assumption and analytic contracts

No declaration in this file introduces an axiom. Every proposition defined
here must be passed as a visible theorem hypothesis or proved.
A successful `#print axioms` check does not discharge such hypotheses.

The only intended literature assumption is `correlationImport`.
The other propositions name the mathematical contracts used in the development.
The endpoints module proves
all three cases using only the import and Model Lemma.
They are not additional literature imports.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- The correlation proposition in its integrated form.

Absolute constants precede `A`; only the threshold may depend on `A`.
No assumption on `g₂(p)` or on higher prime powers is imposed beyond
`OneBoundedMultiplicative`. In particular, zeros remain allowed.
The functions are quantified before the `u` integral and remain fixed in it.
`A` is real, rather than implicitly restricted to integer exponents.
-/
def correlationImport : Prop :=
  
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    
    ∀ A : ℝ, 1 ≤ A →

      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →

          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            OneBoundedMultiplicative g₁ → OneBoundedMultiplicative g₂ →
            
            (∀ p : ℕ, p.Prime → (lambda X) ^ A < (p : ℝ) →
              (p : ℝ) ≤ X ^ (2 : ℕ) → g₁ p = ePhase ϑ) →
            
            distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) ϑ →

            ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
              (W : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(b : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
              h₁ ≠ h₂ →
              
              logarithmicMean
                (fun u => ‖normalizedCorrelation g₁ g₂ W b h₁ h₂ u‖) X ≤
                  C * Real.exp (-a * Real.sqrt (lambda X))

/-- `eq:res-collision-integrated`:
absolute integrated deviation in the minus case. -/
def integratedCollisionMinus : Prop :=
  Tendsto (logarithmicMean absoluteMinus) atTop (𝓝 0)

/-- Absolute integrated deviation in the binary marked case, for every fixed R. -/
def integratedCollisionTau : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    Tendsto (logarithmicMean (absoluteTau LambertDigits.Digits.Laws.elementaryMarkDensity R))
      atTop (𝓝 0)

/-- The plus variant of the absolute integrated deviation. -/
def integratedCollisionPlus : Prop :=
  Tendsto (logarithmicMean absolutePlus) atTop (𝓝 0)

/-- Established low-frequency contract (`LambertDigits.Collision.LowFrequencyClosure`):
the actual unordered kernel sum approaches 1/2 uniformly throughout
the inner square-root window. X stays fixed in L₀,H and in the prime window.
-/
def lowFrequencyMinus : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u : ℝ,
    Real.sqrt X ≤ u → u ≤ X →
      ‖deepOmegaContribution X u - (1 / 2 : ℂ)‖ ≤ ε

/-- Established contract for the low-frequency step from the stated
uniform model assumption. No additional literature assumption is used. -/
def lowFrequencyAnalysisMinus : Prop :=
  LambertDigits.Arithmetic.Model.modelLemma26Uniform → lowFrequencyMinus

/-- Precise marked low-frequency contract.
For every fixed mark class, the actual source kernel weighted by both marks
is approximated uniformly in the inner scale window.
The fixed periodic approximation is chosen before taking the limit. -/
def lowFrequencyTau : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ γ : LambertDigits.Digits.Laws.OddResidue R,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X →
        ‖deepTauContribution R γ X u -
          (((LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ ε

/-- Established marked low-frequency contract from the stated model assumption.
`LambertDigits.Collision.LowFrequencyTauClosure` completes it without an additional assumption.
-/
def lowFrequencyAnalysisTau : Prop :=
  LambertDigits.Arithmetic.Model.modelLemma26Uniform → lowFrequencyTau

/-- Established analytic contract for the minus case, The integrated minus-collision theorem uses only the two stated inputs. -/
def collisionAnalysisMinus : Prop :=
  correlationImport → LambertDigits.Arithmetic.Model.modelLemma26Uniform → integratedCollisionMinus

/-- Established marked analytic contract, The integrated marked-collision theorem uses only the import and the model lemma. -/
def collisionAnalysisTau : Prop :=
  correlationImport → LambertDigits.Arithmetic.Model.modelLemma26Uniform → integratedCollisionTau

/-- Established plus contract: reflection of the sign in the Fourier exponent,
The integrated plus-collision theorem completes this contract. -/
def collisionAnalysisPlus : Prop :=
  correlationImport → LambertDigits.Arithmetic.Model.modelLemma26Uniform → integratedCollisionPlus

/-- Established contract: passage from the collision integral to the
integrated full dilation error, -/
def scalesTransferMinus : Prop :=
  integratedCollisionMinus →
    LambertDigits.Probability.logScalesPaperSmall (fun _ => dilationMean absoluteMinus)

/-- Established contract: the same scale transfer for every fixed mark R. -/
def scalesTransferTau : Prop :=
  integratedCollisionTau →
    LambertDigits.Probability.logScalesPaperSmall
      (fun R => if 1 ≤ R then dilationMean
        (absoluteTau LambertDigits.Digits.Laws.elementaryMarkDensity R) else fun _ => 0)

/-- Established contract: the same scale transfer in the plus case. -/
def scalesTransferPlus : Prop :=
  integratedCollisionPlus →
    LambertDigits.Probability.logScalesPaperSmall (fun _ => dilationMean absolutePlus)

end LambertDigits.Collision

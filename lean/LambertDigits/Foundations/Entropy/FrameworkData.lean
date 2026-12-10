import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Literal data of the itinerary framework

All discrete entropies in this module are measured in bits.
A coupling is an arbitrary joint countable distribution: there is
explicitly no independence requirement between model and remainder.
At positive real scales, the natural-number counting sample is the same
as the paper's integer sample. Model states and remainder values are
encoded countably.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Entropy

/-- The actual positions in `(Y,2Y]`, with `Y ≥ 1` always used later. -/
def positions (Y : ℝ) : Finset ℕ := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊

def name (a : ℕ → ℕ) (r m : ℕ) : Fin r → ℕ := fun j => a (m + j.val)

/-- Pushforward of a countable real probability mass function. -/
def imageMass {Ω α : Type*} (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑' ω, if X ω = a then p ω else 0

def discreteEntropyBit {Ω α : Type*} (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  (∑' a, -(imageMass p X a) * Real.log (imageMass p X a)) / Real.log 2

def finiteEntropy {Ω α : Type*} (p : Ω → ℝ) (X : Ω → α) : Prop :=
  Summable (fun a => -(imageMass p X a) * Real.log (imageMass p X a))

def conditionalEntropyBit {Ω α β : Type*} (p : Ω → ℝ)
    (X : Ω → α) (Y : Ω → β) : ℝ :=
  discreteEntropyBit p (fun ω => (X ω, Y ω)) - discreteEntropyBit p Y

def uniformMass (S : Finset ℕ) (n : ℕ) : ℝ :=
  if n ∈ S then (S.card : ℝ)⁻¹ else 0

def empiricalNamesEntropy (a : ℕ → ℕ) (r : ℕ) (Y : ℝ) : ℝ :=
  discreteEntropyBit (uniformMass (positions Y)) (fun m => name a r m)

def dilations (D : ℕ) : Finset ℕ := Finset.Ioc (D / 2) D

/-- `lcm(1,...,D)` times the squarefree product of the primes at most `D`. -/
def frameworkModulus (D : ℕ) : ℕ :=
  LambertDigits.Arithmetic.Model.divisorModulus D * ∏ p ∈ (Finset.range (D + 1)).filter Nat.Prime, p

def residueClassesSample (N : ℝ) (Q : ℕ) (s : Fin Q) : Finset ℕ :=
  (positions N).filter fun n => n % Q = s.val

/-- The data at one output scale. No relation between the auxiliary cutoff Z* and `W` is imposed. -/
structure FrameworkScale (Θ : Type*) where
  D : ℕ
  ell : ℕ
  p : Fin (frameworkModulus D) → ℕ → ℝ
  source : Fin (frameworkModulus D) → ℕ → ℕ
  Z : Fin (frameworkModulus D) → ℕ → ℕ
  zStar : Fin (frameworkModulus D) → ℕ → ℕ
  W : Fin (frameworkModulus D) → ℕ → ℕ
  restAlphabet : Finset ℕ
  modelName : Θ → Fin (frameworkModulus D) → ℕ → ℕ →
    (↥(dilations D) → Fin ell → ℕ)
  eta : Fin (frameworkModulus D) → ℕ → ℕ → ℕ
  gain : Fin (frameworkModulus D) → ℕ → ℕ → ℝ

namespace FrameworkScale

variable {Θ : Type*} (S : FrameworkScale Θ)

def M : ℕ := (dilations S.D).card
def N (Y : ℝ) : ℝ := S.D * Y

def start (s : Fin (frameworkModulus S.D)) (ω : ℕ) (d : ↥(dilations S.D)) : ℕ :=
  ⌈(S.source s ω : ℝ) / (d.val : ℝ)⌉₊

def mixedMass (x : Fin (frameworkModulus S.D) × ℕ) : ℝ :=
  S.p x.1 x.2 / (frameworkModulus S.D : ℝ)

def trueNames (a : Θ → ℕ → ℕ) (θ : Θ)
    (x : Fin (frameworkModulus S.D) × ℕ) : ↥(dilations S.D) → Fin S.ell → ℕ :=
  fun d => name (a θ) S.ell (S.start x.1 x.2 d)

def reconstructedNames (θ : Θ) (x : Fin (frameworkModulus S.D) × ℕ) :
    ↥(dilations S.D) → Fin S.ell → ℕ :=
  S.modelName θ x.1 (S.W x.1 x.2) (S.Z x.1 x.2)

def meanRemainderEntropy : ℝ :=
  (∑ s, discreteEntropyBit (S.p s) (S.W s)) / (frameworkModulus S.D : ℝ)

def middleGain : ℝ :=
  (∑ s, ∑' ω, S.p s ω * S.gain s (S.W s ω)
    (S.eta s (S.W s ω) (S.zStar s ω))) / (frameworkModulus S.D : ℝ)

def reconstructionCost [MeasurableSpace Θ] (μ : Measure Θ) (a : Θ → ℕ → ℕ) : ℝ :=
  ∫ θ, conditionalEntropyBit S.mixedMass (S.reconstructedNames θ) (S.trueNames a θ) ∂μ

end FrameworkScale

/-- Deterministic itineraries, their common finite alphabets, and the scale family. -/
structure FrameworkData (Θ : Type*) where
  a : Θ → ℕ → ℕ
  K : ℕ → ℕ
  alphabet : (r : ℕ) → Θ → Finset (Fin r → ℕ)
  scale : ℝ → FrameworkScale Θ
  h : ℝ
  error : ℝ → ℝ
  gainError : ℝ → ℝ

namespace FrameworkData

variable {Θ : Type*} [MeasurableSpace Θ] (F : FrameworkData Θ) (μ : Measure Θ)

def H (r : ℕ) (Y : ℝ) : ℝ := ∫ θ, empiricalNamesEntropy (F.a θ) r Y ∂μ

def scalesFilter (𝒴 : Set ℝ) : Filter ℝ := atTop ⊓ Filter.principal 𝒴

/-- All hypotheses of Proposition, before its entropy argument.
The finite-entropy and integrability clauses spell out the paper's measurable
families and the finite entropy subtractions.
-/
structure Assumptions (𝒴 : Set ℝ) : Prop where
  unbounded : (scalesFilter 𝒴).NeBot
  h_pos : 0 < F.h
  alphabetNames : ∀ r θ m, name (F.a θ) r m ∈ F.alphabet r θ
  alphabet_card : ∀ r θ, (F.alphabet r θ).card ≤ F.K r
  alphabet_rate : Tendsto (fun r : ℕ => Real.logb 2 (F.K r) / (r : ℝ)) atTop (𝓝 F.h)
  D_tendsto : Tendsto (fun Y => (F.scale Y).D) (scalesFilter 𝒴) atTop
  ell_tendsto : Tendsto (fun Y => (F.scale Y).ell) (scalesFilter 𝒴) atTop
  ellSmall : Tendsto (fun Y => ((F.scale Y).ell : ℝ) / Y) (scalesFilter 𝒴) (𝓝 0)
  modulusSmall : Tendsto (fun Y =>
    ((frameworkModulus (F.scale Y).D : ℝ) + (F.scale Y).D) / (F.scale Y).N Y)
    (scalesFilter 𝒴) (𝓝 0)
  errorZero : Tendsto F.error (scalesFilter 𝒴) (𝓝 0)
  gainErrorZero : Tendsto F.gainError (scalesFilter 𝒴) (𝓝 0)
  laws : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, (∀ ω, 0 ≤ (F.scale Y).p s ω) ∧ HasSum ((F.scale Y).p s) 1
  sourceUniform : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s n, imageMass ((F.scale Y).p s) ((F.scale Y).source s) n =
      uniformMass (residueClassesSample ((F.scale Y).N Y) (frameworkModulus (F.scale Y).D) s) n
  modelFinite : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, finiteEntropy ((F.scale Y).p s) ((F.scale Y).zStar s)
  coupling : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s, (∑' ω, if (F.scale Y).Z s ω ≠ (F.scale Y).zStar s ω
      then (F.scale Y).p s ω else 0) ≤ F.error Y
  remainderFinite : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ s ω, (F.scale Y).W s ω ∈ (F.scale Y).restAlphabet
  remainderSmall : Tendsto (fun Y => (F.scale Y).meanRemainderEntropy /
    ((F.scale Y).M * (F.scale Y).ell : ℝ)) (scalesFilter 𝒴) (𝓝 0)
  modelAlphabet : ∀ᶠ Y in scalesFilter 𝒴,
    ∀ θ s w z d, (F.scale Y).modelName θ s w z d ∈ F.alphabet (F.scale Y).ell θ
  reconstruct : Tendsto (fun Y => (F.scale Y).reconstructionCost μ F.a /
    ((F.scale Y).M * (F.scale Y).ell : ℝ)) (scalesFilter 𝒴) (𝓝 0)
  gain_nonneg : ∀ᶠ Y in scalesFilter 𝒴, ∀ s w e, 0 ≤ (F.scale Y).gain s w e
  atomBound : ∀ᶠ Y in scalesFilter 𝒴, ∀ θ s w c e,
    (∑' ω, if (F.scale Y).modelName θ s w ((F.scale Y).zStar s ω) = c ∧
      (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) ≤
    (∑' ω, if (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) * (2 : ℝ) ^ (-(F.scale Y).gain s w e)
  gain : ∀ᶠ Y in scalesFilter 𝒴,
    (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
      (F.scale Y).middleGain
  names_measurable : ∀ r Y, Integrable (fun θ => empiricalNamesEntropy (F.a θ) r Y) μ
  modelMeasurable : ∀ᶠ Y in scalesFilter 𝒴, Integrable (fun θ => discreteEntropyBit
    (F.scale Y).mixedMass ((F.scale Y).reconstructedNames θ)) μ
  trueMeasurable : ∀ᶠ Y in scalesFilter 𝒴, Integrable (fun θ => discreteEntropyBit
    (F.scale Y).mixedMass ((F.scale Y).trueNames F.a θ)) μ
  costMeasurable : ∀ᶠ Y in scalesFilter 𝒴, Integrable (fun θ => conditionalEntropyBit
    (F.scale Y).mixedMass ((F.scale Y).reconstructedNames θ)
      ((F.scale Y).trueNames F.a θ)) μ

def conclusion (𝒴 : Set ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → F.h ≤ Filter.liminf (fun Y => F.H μ r Y / (r : ℝ)) (scalesFilter 𝒴)

end FrameworkData
end LambertDigits.Foundations.Entropy

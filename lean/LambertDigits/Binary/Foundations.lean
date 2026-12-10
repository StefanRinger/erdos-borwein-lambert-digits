import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Digits.Laws.ReflectionWords
import LambertDigits.Digits.Laws.Assumptions
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Finsupp.Basic

/-! # Literal data and laws of Section

The exponents follow Section: `a = c^t`, `B = c^r`.
All ordinary primes are active. Ordinary higher local values may have signs.
Types retain exceptional valuations, ordinary repeated valuations, and the
source residue. Their densities below are actual lower natural densities;
existence of the corresponding limits is a proof obligation, not a field.

The circle model is the actual independent Poisson product and its circle
sum. Defining a total `tsum` does not assert its convergence or measurability.
Those assertions belong to the model proof, as do probability and atomlessness.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal

namespace LambertDigits.Binary

structure GeneralLocalData (a : ℕ) where
  two_le_a : 2 ≤ a
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  G : ℕ → ℕ → ℤ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 1 = a
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  K : ℝ
  two_le_K : 2 ≤ K
  C : ℕ → ℝ
  one_le_C : ∀ p ∈ S₀, 1 ≤ C p
  G_growth : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → ∀ v : ℕ,
    |(G p v : ℝ)| ≤ K ^ v
  H_growth : ∀ p ∈ S₀, ∀ v : ℕ, |(H p v : ℝ)| ≤ C p * K ^ v

def GeneralLocalData.localFactor {a : ℕ} (d : GeneralLocalData a) (p v : ℕ) : ℤ :=
  if p ∈ d.S₀ then d.H p v else d.G p v

def GeneralLocalData.coeff {a : ℕ} (d : GeneralLocalData a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p)

def phasePeriod (r t : ℕ) : ℕ := t / Nat.gcd r t

/-- Countable, possibly redundant ambient type space; impossible types have density zero. -/
abbrev LocalType := (ℕ →₀ ℕ) × ℕ

def sourceType {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) : LocalType :=
  (n.factorization.filter (fun p => p ∈ d.S₀ ∨ 2 ≤ n.factorization p), n % q)

def sourceTypeFrequency {a : ℕ} (d : GeneralLocalData a) (q : ℕ)
    (T : LocalType) (N : ℕ) : ℝ := by
  classical
  exact (((Ioc 0 N).filter (fun n => sourceType d q n = T)).card : ℝ) / N

def typeDensity {a : ℕ} (d : GeneralLocalData a) (q : ℕ) (T : LocalType) : ℝ :=
  Filter.liminf (sourceTypeFrequency d q T) atTop

/-- Equation `eq:res-proxy-weight`, with every exceptional zero-valuation factor. -/
def typeWeight {a : ℕ} (d : GeneralLocalData a) (T : LocalType) : ℚ :=
  (∏ p ∈ d.S₀, (d.H p (T.1 p) : ℚ) / (a : ℚ) ^ (if T.1 p = 0 then 0 else 1)) *
    ∏ p ∈ T.1.support \ d.S₀,
      if 2 ≤ T.1 p then (d.G p (T.1 p) : ℚ) / a else 1

abbrev ProxyIndex (r : ℕ) := ℤ × Fin r × LocalType
abbrev ProxySample (r : ℕ) := ProxyIndex r → ℕ

def proxyRate {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (ψ : ℕ) (i : ProxyIndex r) : ℝ≥0 :=
  if Int.ModEq (t : ℤ) ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
      (-(r : ℤ) * (i.2.2.2 : ℤ)) then
    Real.toNNReal ((t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2)
  else 0

def proxyJump {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (i : ProxyIndex r) : ℝ :=
  (c : ℝ) ^ i.2.1.val * (typeWeight d i.2.2 : ℝ) *
    ((c ^ r : ℕ) : ℝ) ^ (-i.1)

def proxyPoissonProduct {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    Measure (ProxySample r) :=
  Measure.infinitePi (fun i => poissonMeasure (proxyRate d ψ i))

def proxyCircleSum {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (ω : ProxySample r) : UnitAddCircle :=
  ∑' i, (((ω i : ℝ) * proxyJump d i : ℝ) : UnitAddCircle)

def proxyCircleMeasure {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    Measure UnitAddCircle :=
  (proxyPoissonProduct (r := r) d ψ).map (proxyCircleSum (r := r) d)

instance proxyPoissonProduct_isProbability {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    IsProbabilityMeasure (proxyPoissonProduct (r := r) d ψ) := by
  unfold proxyPoissonProduct
  infer_instance

instance proxyCircleMeasure_isFinite {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    IsFiniteMeasure (proxyCircleMeasure (r := r) d ψ) := by
  unfold proxyCircleMeasure
  infer_instance

def proxyCircleLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (ψ : ℕ) :
    FiniteMeasure UnitAddCircle := ⟨proxyCircleMeasure (r := r) d ψ, inferInstance⟩

def proxyFourierTerm {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (ψ : ℕ) (h : ℤ) (i : ProxyIndex r) : ℂ :=
  (proxyRate d ψ i : ℂ) * (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump d i) - 1)

def phasePositions (q ψ : ℕ) (Y : ℝ) : Finset ℕ :=
  (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m => m % q = ψ)

/-- The equivalent `q/Y` normalization of the paper's conditional empirical law. -/
def phaseEmpirical (B q ψ : ℕ) (α Y : ℝ) : FiniteMeasure UnitAddCircle :=
  LambertDigits.Digits.Laws.weightedCircleEmpirical B α (phasePositions q ψ Y)
    (fun _ => Real.toNNReal ((q : ℝ) / Y))

def phaseWordLogFrequency (B q ψ : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) : ℝ := by
  classical
  exact (q : ℝ) / Real.log X *
    ∑ m ∈ (Ioc 0 ⌊X⌋₊).filter
      (fun m => m % q = ψ ∧ LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v), (m : ℝ)⁻¹

def generalModelProperties {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  ∀ ψ : ℕ, ψ < phasePeriod r t →
    IsProbabilityMeasure (proxyCircleMeasure (r := r) d ψ) ∧
    NullSingletonClass (proxyCircleMeasure (r := r) d ψ) ∧
    (∀ h : ℤ, Summable (proxyFourierTerm (r := r) d ψ h) ∧
      LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) d ψ) h =
        Complex.exp (∑' i, proxyFourierTerm (r := r) d ψ h i))

def generalScaleLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    ∀ ψ : ℕ, ψ < phasePeriod r t →
      Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff))
        (atTop ⊓ 𝓟 𝒴) (𝓝 (proxyCircleLaw (r := r) d ψ))

def generalWordLaw {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
    Tendsto (phaseWordLogFrequency (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 (((LambertDigits.Digits.Laws.signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
        (proxyCircleLaw (r := r) d ψ))
        (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))

/-- Literal pure local-factor witnesses of Definition.
-/
structure PureLocalData {c t : ℕ} (d : GeneralLocalData (c ^ t)) where
  e : ℕ → ℕ → ℕ
  u : ℕ → ℕ → ℤ
  factor : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    d.localFactor p v = (c : ℤ) ^ e p v * u p v
  zero : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    d.localFactor p v = 0 → e p v = 0 ∧ u p v = 0
  unit : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    d.localFactor p v ≠ 0 → Nat.Coprime (u p v).natAbs c
  ordinary_zero : ∀ p : ℕ, Nat.Prime p → p ∉ d.S₀ → e p 0 = 0 ∧ u p 0 = 1
  ordinary_one : ∀ p : ℕ, Nat.Prime p → p ∉ d.S₀ → e p 1 = t ∧ u p 1 = 1
  C : ℝ
  one_le_C : 1 ≤ C
  exponent_ordinary : ∀ p : ℕ, Nat.Prime p → p ∉ d.S₀ → ∀ v : ℕ,
    (e p v : ℝ) ≤ C * v
  exponent_exceptional : ∀ p ∈ d.S₀, ∀ v : ℕ,
    (e p v : ℝ) ≤ e p 0 + C * v
  unit_growth : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    |(u p v : ℝ)| ≤ C * (1 + (v : ℝ)) ^ C

def PureLocalData.exponent {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (n : ℕ) : ℕ :=
  (∑ p ∈ d.S₀, s.e p (n.factorization p)) +
    ∑ p ∈ n.factorization.support \ d.S₀, s.e p (n.factorization p)

def PureLocalData.unitMark {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, s.u p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, s.u p (n.factorization p)

def pureMarkDensity {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (u φ : ℤ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n =>
    if s.unitMark n = u ∧ ((s.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t then 1 else 0)

abbrev PureIndex (r : ℕ) := ℕ × Fin r × ℤ

def pureRate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) (i : PureIndex r) : ℝ≥0 :=
  if i.2.2 ≠ 0 ∧ Nat.Coprime i.2.2.natAbs c then
    Real.toNNReal ((t : ℝ) / r * pureMarkDensity s r i.2.2
      ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1 + 1)))
  else 0

def pureCircleMeasure {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) : Measure UnitAddCircle :=
  (Measure.infinitePi (fun i : PureIndex r => poissonMeasure (pureRate s ψ i))).map
    (fun ω : PureIndex r → ℕ => ∑' i,
      (((ω i : ℝ) * (i.2.2 : ℝ) * (c : ℝ) ^ i.2.1.val /
        ((c ^ r : ℕ) : ℝ) ^ (i.1 + 1) : ℝ) : UnitAddCircle))

def generalPureAgreement {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  ∀ s : PureLocalData d, ∀ ψ : ℕ, ψ < phasePeriod r t →
    proxyCircleMeasure (r := r) d ψ = pureCircleMeasure (r := r) s ψ

/-- Full statement of Theorem, including the actual Poisson law,
absolute-value word convention, and equality with the pure model.
-/
def ResonanceConclusion {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  generalModelProperties (r := r) d ∧ generalScaleLaw (r := r) d ∧ generalWordLaw (r := r) d ∧
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r) (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) ∧
    generalPureAgreement (r := r) d

end LambertDigits.Binary

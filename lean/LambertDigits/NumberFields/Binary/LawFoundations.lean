import LambertDigits.Binary.Foundations

/-! # Weighted local data for the binary phase law

The ordinary first factors of the partially active carrier have arbitrary
positive bounded integer multiples of the phase period. The actual
higher local values, signed units and exceptional factors are retained.
The circle rate formulas use the actual exponent modulo the period.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal

namespace LambertDigits.NumberFields.Binary.Law

structure PartiallyActiveFactors (a : ℕ) where
  two_le_a : 2 ≤ a
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  P₀ : Set ℕ
  P₀_prime : ∀ p ∈ P₀, Nat.Prime p
  P₀_disjoint : ∀ p ∈ P₀, p ∉ S₀
  primeMultiplier : ℕ → ℕ
  primeMultiplier_pos : ∀ p ∈ P₀, 0 < primeMultiplier p
  maxMultiplier : ℕ
  primeMultiplier_le : ∀ p ∈ P₀, primeMultiplier p ≤ maxMultiplier
  G : ℕ → ℕ → ℤ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one_active : ∀ p ∈ P₀, G p 1 = (a : ℤ) ^ primeMultiplier p
  G_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → p ∉ P₀ → G p 1 = 1
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  K : ℝ
  two_le_K : 2 ≤ K
  C : ℕ → ℝ
  one_le_C : ∀ p ∈ S₀, 1 ≤ C p
  G_growth : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → ∀ v : ℕ,
    |(G p v : ℝ)| ≤ K ^ v
  H_growth : ∀ p ∈ S₀, ∀ v : ℕ, |(H p v : ℝ)| ≤ C p * K ^ v
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  active_mertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ₀

def PartiallyActiveFactors.localFactor {a : ℕ} (d : PartiallyActiveFactors a)
    (p v : ℕ) : ℤ := if p ∈ d.S₀ then d.H p v else d.G p v

def PartiallyActiveFactors.coeff {a : ℕ} (d : PartiallyActiveFactors a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, d.G p (n.factorization p)

/-- local exponents with finite positive prime weights.
-/
structure PartiallyActiveData (c t : ℕ) where
  two_le_c : 2 ≤ c
  one_le_t : 1 ≤ t
  factors : PartiallyActiveFactors (c ^ t)
  e : ℕ → ℕ → ℕ
  u : ℕ → ℕ → ℤ
  factor : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v = (c : ℤ) ^ e p v * u p v
  zero : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v = 0 → e p v = 0 ∧ u p v = 0
  unit : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    factors.localFactor p v ≠ 0 → Nat.Coprime (u p v).natAbs c
  ordinary_zero : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ → e p 0 = 0 ∧ u p 0 = 1
  ordinary_one_active : ∀ p ∈ factors.P₀, e p 1 = t * factors.primeMultiplier p ∧ u p 1 = 1
  ordinary_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ →
    p ∉ factors.P₀ → e p 1 = 0 ∧ u p 1 = 1
  C : ℝ
  one_le_C : 1 ≤ C
  exponent_ordinary : ∀ p : ℕ, Nat.Prime p → p ∉ factors.S₀ → ∀ v : ℕ,
    (e p v : ℝ) ≤ C * v
  exponent_exceptional : ∀ p ∈ factors.S₀, ∀ v : ℕ,
    (e p v : ℝ) ≤ e p 0 + C * v
  unit_growth : ∀ p : ℕ, Nat.Prime p → ∀ v : ℕ,
    |(u p v : ℝ)| ≤ C * (1 + (v : ℝ)) ^ C

def PartiallyActiveData.exponent {c t : ℕ} (d : PartiallyActiveData c t) (n : ℕ) : ℕ :=
  (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
    ∑ p ∈ n.factorization.support \ d.factors.S₀, d.e p (n.factorization p)

def PartiallyActiveData.unitMark {c t : ℕ} (d : PartiallyActiveData c t) (n : ℕ) : ℤ :=
  (∏ p ∈ d.factors.S₀, d.u p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.factors.S₀, d.u p (n.factorization p)

def PartiallyActiveData.markDensity {c t : ℕ} (d : PartiallyActiveData c t)
    (r : ℕ) (u φ : ℤ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n =>
    if d.unitMark n = u ∧ ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t then 1 else 0)

/-- Column `j+1`, subcell ρ, integer mark u. -/
abbrev partiallyActiveIndex (r : ℕ) := ℕ × Fin r × ℤ

def PartiallyActiveData.rate {c t : ℕ} (d : PartiallyActiveData c t)
    (r ψ : ℕ) (i : partiallyActiveIndex r) : ℝ≥0 :=
  if i.2.2 ≠ 0 ∧ Nat.Coprime i.2.2.natAbs c then
    Real.toNNReal ((t : ℝ) / r * d.markDensity r i.2.2
      ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1 + 1)))
  else 0

def PartiallyActiveData.circleMeasure {c t : ℕ} (d : PartiallyActiveData c t)
    (r ψ : ℕ) : Measure UnitAddCircle :=
  (Measure.infinitePi (fun i : partiallyActiveIndex r => poissonMeasure (d.rate r ψ i))).map
    (fun ω : partiallyActiveIndex r → ℕ => ∑' i,
      (((ω i : ℝ) * (i.2.2 : ℝ) * (c : ℝ) ^ i.2.1.val /
        ((c ^ r : ℕ) : ℝ) ^ (i.1 + 1) : ℝ) : UnitAddCircle))

instance PartiallyActiveData.circleMeasure_isFinite {c t : ℕ} (d : PartiallyActiveData c t)
    (r ψ : ℕ) : IsFiniteMeasure (d.circleMeasure r ψ) := by
  unfold PartiallyActiveData.circleMeasure
  infer_instance

def PartiallyActiveData.circleLaw {c t : ℕ} (d : PartiallyActiveData c t)
    (r ψ : ℕ) : FiniteMeasure UnitAddCircle := ⟨d.circleMeasure r ψ, inferInstance⟩

def PartiallyActiveData.scaleLaw {c t : ℕ} (d : PartiallyActiveData c t) (r : ℕ) : Prop :=
  ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t →
      Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff))
        (atTop ⊓ 𝓟 𝒴) (𝓝 (d.circleLaw r ψ))

def PartiallyActiveData.wordLaw {c t : ℕ} (d : PartiallyActiveData c t) (r : ℕ) : Prop :=
  ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
    Tendsto (LambertDigits.Binary.phaseWordLogFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) L v) atTop
      (𝓝 (((LambertDigits.Digits.Laws.signedCircleLaw
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) (d.circleLaw r ψ))
        (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))

def PartiallyActiveData.hasCircleLaws {c t : ℕ} (d : PartiallyActiveData c t) (r : ℕ) : Prop :=
  d.scaleLaw r ∧ d.wordLaw r ∧
    (∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t →
      IsProbabilityMeasure (d.circleMeasure r ψ) ∧
      NullSingletonClass (d.circleMeasure r ψ) ∧
      LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) 1 ≠ 0) ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff)

end LambertDigits.NumberFields.Binary.Law

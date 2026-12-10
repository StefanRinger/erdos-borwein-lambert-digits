import LambertDigits.Probability.BudgetBasis
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Discrete measure bridges for the countable adapters

`InformationTheory.klDiv` is Mathlib's extended nonnegative KL divergence.
Under absolute continuity in the correct direction, the finite bridge
below identifies it exactly with `ENNReal.ofReal (LambertDigits.Probability.kl...)`.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open Finset MeasureTheory InformationTheory

namespace LambertDigits.Probability

/-- On countable alphabets, absolute continuity at every atom suffices. -/
theorem absolute_continuous_of_atoms {α : Type*} [Countable α] [MeasurableSpace α]
    {μ ν : Measure α} (h : ∀ a, μ {a} ≠ 0 → ν {a} ≠ 0) : μ ≪ ν := by
  intro A hA
  apply (measure_null_iff_singleton (Set.to_countable A)).2
  intro a ha
  by_contra hμ
  exact h a hμ (measure_mono_null (Set.singleton_subset_iff.mpr ha) hA)

/-- The Radon–Nikodým density at an atom of positive reference mass. -/
theorem rnDeriv_atom {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (a : α) (ha : ν {a} ≠ 0) :
    μ.rnDeriv ν a = μ {a} / ν {a} := by
  have h := Measure.setLIntegral_rnDeriv hμν ({a} : Set α)
  rw [lintegral_singleton] at h
  rw [← h, ENNReal.mul_div_cancel_right ha (measure_ne_top ν {a})]

/-- The log-likelihood ratio as a quotient of real atom masses. -/
theorem llr_atom {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (a : α) (ha : ν {a} ≠ 0) :
    llr μ ν a = Real.log (μ.real {a} / ν.real {a}) := by
  rw [llr, rnDeriv_atom μ ν hμν a ha, ENNReal.toReal_div]
  rfl

/-- An integrable upper information value controls the full KL divergence.
Integrability of the likelihood ratio is established, not assumed as an
additional budget condition. -/
theorem klDiv_le_of_llr_le_integrable {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (B : α → ℝ) (hB : Integrable B μ)
    (hupper : ∀ᵐ x ∂μ, llr μ ν x ≤ B x) :
    klDiv μ ν ≤ ENNReal.ofReal (∫ x, B x ∂μ) := by
  have hlower : ∀ᵐ x ∂μ, 1 - (ν.rnDeriv μ x).toReal ≤ llr μ ν x := by
    filter_upwards [exp_neg_llr hμν] with x hx
    have he := Real.add_one_le_exp (-llr μ ν x)
    rw [hx] at he
    linarith
  have hint : Integrable (llr μ ν) μ :=
    integrable_of_le_of_le (stronglyMeasurable_llr μ ν).aestronglyMeasurable
      hlower hupper ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv) hB
  rw [klDiv_of_ac_of_integrable hμν hint, probReal_univ, probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hint hB hupper)

/-- A finite real law as a PMF. -/
def pmfOfLaw {α : Type*} [Fintype α] (p : Law α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p.mass a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.sum_eq_one]
    simp)

/-- The probability measure corresponding to the finite core weights. -/
def massOfLaw {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : Law α) : Measure α := (pmfOfLaw p).toMeasure

instance massOfLawProbability {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : Law α) : IsProbabilityMeasure (massOfLaw p) := by
  unfold massOfLaw
  infer_instance

@[simp] theorem mass_of_law_atom {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) (a : α) :
    massOfLaw p {a} = ENNReal.ofReal (p.mass a) := by
  rw [massOfLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

@[simp] theorem mass_of_law_atom_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) (a : α) :
    (massOfLaw p).real {a} = p.mass a := by
  rw [measureReal_def, mass_of_law_atom, ENNReal.toReal_ofReal (p.nonneg a)]

theorem mass_of_law_absolute_continuous {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : Law α)
    (hpq : absoluteContinuous p.mass q.mass) : massOfLaw p ≪ massOfLaw q := by
  apply absolute_continuous_of_atoms
  intro a ha
  simp only [mass_of_law_atom, ne_eq, ENNReal.ofReal_eq_zero] at ha ⊢
  have hp : p.mass a ≠ 0 := fun h => ha (by rw [h])
  exact not_le.mpr (lt_of_le_of_ne (q.nonneg a) (Ne.symm (hpq a hp)))

/-- Every finite probability measure gives exactly the real atom weights
of the finite-core data structure. -/
def lawOfMass {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] : Law α where
  mass a := μ.real {a}
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

@[simp] theorem law_of_mass_mass {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (a : α) :
    (lawOfMass μ).mass a = μ.real {a} := rfl

@[simp] theorem mass_of_law_law_of_mass {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    massOfLaw (lawOfMass μ) = μ := by
  apply Measure.ext_of_singleton
  intro a
  rw [mass_of_law_atom, law_of_mass_mass, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {a})]

@[simp] theorem law_of_mass_mass_of_law {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) :
    lawOfMass (massOfLaw p) = p := by
  cases p
  unfold lawOfMass
  congr 1
  funext a
  exact mass_of_law_atom_real _ a

theorem law_of_mass_absolute_continuous {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    absoluteContinuous (lawOfMass μ).mass (lawOfMass ν).mass := by
  intro a ha
  have hμa : μ {a} ≠ 0 := by
    intro hz
    apply ha
    simp only [law_of_mass_mass, measureReal_def, hz, ENNReal.toReal_zero]
  have hνa : ν {a} ≠ 0 := fun hz => hμa (hμν hz)
  exact (ENNReal.toReal_pos hνa (measure_ne_top ν {a})).ne'

/-- Finite integrals are exactly the weighted core sum. -/
theorem integral_mass_of_law {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) (f : α → ℝ) :
    (∫ a, f a ∂massOfLaw p) = expectation p.mass f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [expectation, smul_eq_mul, mass_of_law_atom_real]

/-- The exact bridge from finite KL to Mathlib's measure-theoretic notion. -/
theorem kl_div_mass_of_law {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : Law α)
    (hpq : absoluteContinuous p.mass q.mass) :
    klDiv (massOfLaw p) (massOfLaw q) = ENNReal.ofReal (kl p.mass q.mass) := by
  have hac := mass_of_law_absolute_continuous p q hpq
  have hi : Integrable (llr (massOfLaw p) (massOfLaw q)) (massOfLaw p) :=
    Integrable.of_finite
  rw [klDiv_of_ac_of_integrable hac hi, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_fintype hi]
  congr 1
  unfold kl
  apply sum_congr rfl
  intro a _
  simp only [smul_eq_mul, mass_of_law_atom_real]
  by_cases ha : p.mass a = 0
  · simp [ha]
  · have hqa : massOfLaw q {a} ≠ 0 := by
      rw [mass_of_law_atom]
      exact ENNReal.ofReal_ne_zero_iff.mpr
        (lt_of_le_of_ne (q.nonneg a) (Ne.symm (hpq a ha)))
    rw [llr_atom _ _ hac a hqa, mass_of_law_atom_real, mass_of_law_atom_real]

#print axioms klDiv_le_of_llr_le_integrable
#print axioms kl_div_mass_of_law

end LambertDigits.Probability

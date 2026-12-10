import LambertDigits.Rates.Parry.FutureMixing
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Normalizing the actual finite Markov cells -/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Parry
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The probability law obtained by restricting the actual measure to one cell. -/
def conditionalCell (μ : Measure Ω) (cell : ι → Set Ω) (π : ι → ℝ) (i : ι) : Measure Ω :=
  ENNReal.ofReal (1 / π i) • μ.restrict (cell i)

/-- Recovering the actual restricted measure from its normalized cell law. -/
theorem mass_smul_conditionalCell (μ : Measure Ω) (cell : ι → Set Ω) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (i : ι) :
    ENNReal.ofReal (π i) • conditionalCell μ cell π i = μ.restrict (cell i) := by
  rw [conditionalCell, smul_smul, ← ENNReal.ofReal_mul (hπ i).le]
  simp [(hπ i).ne']

/-- The normalized true cell measure has total mass one. -/
theorem conditionalCell_probability (μ : Measure Ω) [IsFiniteMeasure μ]
    (cell : ι → Set Ω) {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hmass : ∀ i, π i = μ.real (cell i)) (i : ι) :
    IsProbabilityMeasure (conditionalCell μ cell π i) := by
  constructor
  rw [conditionalCell, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ← ofReal_measureReal (μ := μ) (s := cell i), ← hmass i,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr (hπ i).le)]
  simp [(hπ i).ne']

/-- Exact normalization of the geometric branch identity for the Parry measure; no symbolic law replaces the restricted actual measure. -/
theorem conditionalCell_map (μ : Measure Ω) (cell : ι → Set Ω) {π : ι → ℝ}
    {P : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i) (hP : ∀ i j, 0 ≤ P i j)
    {T : Ω → Ω} (hT : Measurable T)
    (hbranch : ∀ i, (μ.restrict (cell i)).map T =
      ∑ j, ENNReal.ofReal (π i * P i j / π j) • μ.restrict (cell j)) (i : ι) :
    (conditionalCell μ cell π i).map T =
      ∑ j, ENNReal.ofReal (P i j) • conditionalCell μ cell π j := by
  rw [conditionalCell, Measure.map_smul _ hT.aemeasurable, hbranch, Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  rw [conditionalCell, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr (hπ i).le),
    ← ENNReal.ofReal_mul (hP i j)]
  congr 2
  field_simp [(hπ i).ne', (hπ j).ne']
  <;> ring

/-- The original measure is the stationary mixture of its normalized cells. -/
theorem measure_eq_cell_mixture (μ : Measure Ω) (cell : ι → Set Ω) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hcell : ∀ i, MeasurableSet (cell i))
    (hdis : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (hcover : μ.restrict (⋃ i, cell i) = μ) :
    μ = ∑ i, ENNReal.ofReal (π i) • conditionalCell μ cell π i := by
  simp_rw [mass_smul_conditionalCell μ cell hπ]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hdis hcell, hcover]

/-- Restricting a normalized cell law to its own cell changes nothing. -/
theorem conditionalCell_restrict_self (μ : Measure Ω) (cell : ι → Set Ω)
    (π : ι → ℝ) (i : ι) :
    (conditionalCell μ cell π i).restrict (cell i) = conditionalCell μ cell π i := by
  rw [conditionalCell, Measure.restrict_smul, Measure.restrict_restrict_of_subset Set.Subset.rfl]

/-- Disjoint cells have zero conditional cross-mass. -/
theorem conditionalCell_restrict_disjoint (μ : Measure Ω) (cell : ι → Set Ω)
    (π : ι → ℝ) (hcell : ∀ i, MeasurableSet (cell i)) {i j : ι}
    (hdis : Disjoint (cell i) (cell j)) :
    (conditionalCell μ cell π i).restrict (cell j) = 0 := by
  rw [conditionalCell, Measure.restrict_smul, Measure.restrict_restrict (hcell j),
    Set.inter_comm, Set.disjoint_iff_inter_eq_empty.mp hdis, Measure.restrict_empty, smul_zero]

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.conditionalCell_probability
#print axioms LambertDigits.Rates.Parry.conditionalCell_map
#print axioms LambertDigits.Rates.Parry.measure_eq_cell_mixture

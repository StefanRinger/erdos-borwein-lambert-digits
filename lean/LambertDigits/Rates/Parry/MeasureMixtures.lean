import LambertDigits.Rates.Parry.ConditionalCells

/-! # Exact finite mixtures of the actual conditional state measures -/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Parry
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- A finite nonnegative combination of the original conditional cell laws. -/
def cellMixture (ν : ι → Measure Ω) (a : ι → ℝ) : Measure Ω :=
  ∑ i, ENNReal.ofReal (a i) • ν i

/-- Evaluation of an actual finite mixture, with no truncation of the weights. -/
theorem cellMixture_real (ν : ι → Measure Ω) [∀ i, IsFiniteMeasure (ν i)]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (E : Set Ω) :
    (cellMixture ν a).real E = ∑ i, a i * (ν i).real E := by
  unfold cellMixture Measure.real
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i hi => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν i) E))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha _)]

/-- Total mass of a finite mixture of probability laws. -/
theorem cellMixture_total (ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (cellMixture ν a).real Set.univ = ∑ i, a i := by
  rw [cellMixture_real ν ha]
  simp only [probReal_univ, mul_one]

/-- The actual map of a finite mixture is multiplication by the transition matrix. -/
theorem cellMixture_map {ν : ι → Measure Ω} {P : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (cellMixture ν a).map T = cellMixture ν (a ᵥ* P) := by
  unfold cellMixture
  rw [Measure.map_finset_sum' hT.aemeasurable]
  simp_rw [Measure.map_smul _ hT.aemeasurable, htransition, cellMixture,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.vecMul, dotProduct]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (ha i) (hP i j))]
  apply sum_congr rfl
  intro i hi
  exact (ENNReal.ofReal_mul (ha i)).symm

/-- Iteration of the actual mixture map gives the genuine matrix power. -/
theorem cellMixture_iterate {ν : ι → Measure Ω} {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (cellMixture ν a).map (T^[n]) = cellMixture ν (a ᵥ* P ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : T^[n+1] = T ∘ T^[n] := by funext x; exact Function.iterate_succ_apply' T n x
    rw [heq, ← Measure.map_map hT (hT.iterate n), ih,
      cellMixture_map (fun i j => nonneg_of_mem_rowStochastic hP) hT htransition
        (nonneg_vecMul_of_mem_rowStochastic ((rowStochastic ℝ ι).pow_mem hP n) ha)]
    change cellMixture ν ((a ᵥ* P ^ n) ᵥ* P) = cellMixture ν (a ᵥ* P ^ (n + 1))
    rw [Matrix.vecMul_vecMul, ← pow_succ]

/-- Restricting a mixture commutes with its finite state expansion. -/
theorem cellMixture_restrict (ν : ι → Measure Ω) (a : ι → ℝ) (E : Set Ω) :
    (cellMixture ν a).restrict E = ∑ i, ENNReal.ofReal (a i) • (ν i).restrict E := by
  unfold cellMixture
  change (Measure.restrictₗ E) (∑ i, ENNReal.ofReal (a i) • ν i) = _
  rw [map_sum]
  simp only [Measure.restrictₗ_apply, Measure.restrict_smul]

/-- Cellwise constant observations filter the true mixture weights exactly. -/
theorem cellMixture_restrict_observation {A : Type*} [DecidableEq A]
    (ν : ι → Measure Ω) (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (a : ι → ℝ) (b : A) :
    (cellMixture ν a).restrict {x | obs x = b} =
      cellMixture ν (fun i => if label i = b then a i else 0) := by
  rw [cellMixture_restrict]
  unfold cellMixture
  apply sum_congr rfl
  intro i hi
  rw [hobs]
  split_ifs with h <;> simp [h]

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.cellMixture_iterate
#print axioms LambertDigits.Rates.Parry.cellMixture_restrict_observation

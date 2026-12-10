import LambertDigits.Rates.Parry.MeasureMixtures

/-!
# Actual observed cylinders and matrix powers

This constructs the finite state weights by restricting and pushing forward
the given measures. The events remain the literal observations of iterates.
-/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Parry
variable {Ω ι A : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- The actual cylinder of the first `n` observations. -/
def observedCylinder (T : Ω → Ω) (obs : Ω → A) (w : ℕ → A) : ℕ → Set Ω
  | 0 => Set.univ
  | n + 1 => observedCylinder T obs w n ∩ (T^[n]) ⁻¹' {x | obs x = w n}

/-- Actual terminal state masses after processing `n` observations. -/
def observedWeights (P : Matrix ι ι ℝ) (π : ι → ℝ) (label : ι → A)
    (w : ℕ → A) : ℕ → ι → ℝ
  | 0 => π
  | n + 1 => (fun i => if label i = w n then observedWeights P π label w n i else 0) ᵥ* P

/-- The recursively intersected event is exactly the original observation word. -/
theorem mem_observedCylinder_iff (T : Ω → Ω) (obs : Ω → A) (w : ℕ → A)
    (n : ℕ) (x : Ω) :
    x ∈ observedCylinder T obs w n ↔ ∀ k < n, obs ((T^[k]) x) = w k := by
  induction n with
  | zero => simp [observedCylinder]
  | succ n ih =>
    simp only [observedCylinder, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, ih]
    constructor
    · rintro ⟨h, hn⟩ k hk
      by_cases hkn : k = n
      · simpa only [hkn] using hn
      · exact h k (by omega)
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- All actual observation cylinders are measurable. -/
theorem observedCylinder_measurable {T : Ω → Ω} (hT : Measurable T)
    {obs : Ω → A} (hobs : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n : ℕ) :
    MeasurableSet (observedCylinder T obs w n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.inter ((hobs (w n)).preimage (hT.iterate n))

/-- Terminal weights are nonnegative without normalizing the past event. -/
theorem observedWeights_nonneg {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (label : ι → A) (w : ℕ → A) (n : ℕ) :
    ∀ i, 0 ≤ observedWeights P π label w n i := by
  induction n with
  | zero => exact hπ
  | succ n ih =>
    apply nonneg_vecMul_of_mem_rowStochastic hP
    intro i
    split_ifs
    · exact ih i
    · exact le_refl 0

/-- Restriction to an actual word, followed by its actual time evolution,
produces exactly the recursively constructed state mixture. -/
theorem observedCylinder_pushforward (μ : Measure Ω) (ν : ι → Measure Ω)
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hinit : μ = cellMixture ν π)
    {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n : ℕ) :
    (μ.restrict (observedCylinder T obs w n)).map (T^[n]) =
      cellMixture ν (observedWeights P π label w n) := by
  induction n with
  | zero => simpa only [observedCylinder, Function.iterate_zero, Measure.restrict_univ, Measure.map_id,
      observedWeights] using hinit
  | succ n ih =>
    have heq : T^[n+1] = T ∘ T^[n] := by funext x; exact Function.iterate_succ_apply' T n x
    have hrestrict : μ.restrict (observedCylinder T obs w (n+1)) =
        (μ.restrict (observedCylinder T obs w n)).restrict
          ((T^[n]) ⁻¹' {x | obs x = w n}) := by
      rw [Measure.restrict_restrict ((hfiber (w n)).preimage (hT.iterate n))]
      congr 1
      exact Set.inter_comm _ _
    rw [heq, ← Measure.map_map hT (hT.iterate n), hrestrict,
      ← Measure.restrict_map (hT.iterate n) (hfiber (w n)), ih,
      cellMixture_restrict_observation ν label obs hobs,
      cellMixture_map (fun i j => nonneg_of_mem_rowStochastic hP) hT htransition]
    · rfl
    · intro i
      split_ifs
      · exact observedWeights_nonneg hP hπ label w n i
      · exact le_refl 0

/-- Exact probability of the original observation word. -/
theorem observedCylinder_mass (μ : Measure Ω) (ν : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hinit : μ = cellMixture ν π)
    {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n : ℕ) :
    μ.real (observedCylinder T obs w n) = ∑ i, observedWeights P π label w n i := by
  have h := congrArg (fun ρ : Measure Ω => ρ.real Set.univ)
    (observedCylinder_pushforward μ ν hP hπ hinit hT htransition label obs hobs hfiber w n)
  rw [map_measureReal_apply (hT.iterate n) MeasurableSet.univ, Set.preimage_univ,
    measureReal_restrict_apply_univ,
    cellMixture_total ν (observedWeights_nonneg hP hπ label w n)] at h
  exact h

/-- Exact joint probability with any measurable future event, at the literal gap. -/
theorem observedCylinder_future_mass (μ : Measure Ω) (ν : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hinit : μ = cellMixture ν π)
    {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n g : ℕ)
    {F : Set Ω} (hF : MeasurableSet F) :
    μ.real (observedCylinder T obs w n ∩ (T^[n+g]) ⁻¹' F) =
      pastFutureMass P (observedWeights P π label w n) (fun j => (ν j).real F) g := by
  have heq : T^[n+g] = T^[g] ∘ T^[n] := by rw [Nat.add_comm n g, Function.iterate_add]
  have hnon := observedWeights_nonneg hP hπ label w n
  calc
    _ = ((μ.restrict (observedCylinder T obs w n)).map (T^[n+g])).real F := by
      rw [map_measureReal_apply (hT.iterate (n+g)) hF,
        measureReal_restrict_apply (hF.preimage (hT.iterate (n+g))), Set.inter_comm]
    _ = (cellMixture ν (observedWeights P π label w n ᵥ* P ^ g)).real F := by
      rw [heq, ← Measure.map_map (hT.iterate g) (hT.iterate n),
        observedCylinder_pushforward μ ν hP hπ hinit hT htransition label obs hobs hfiber w n,
        cellMixture_iterate hP hT htransition hnon g]
    _ = _ := by
      rw [cellMixture_real ν (nonneg_vecMul_of_mem_rowStochastic ((rowStochastic ℝ ι).pow_mem hP g) hnon)]
      simp only [Matrix.vecMul, dotProduct, pastFutureMass, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.observedCylinder_pushforward
#print axioms LambertDigits.Rates.Parry.observedCylinder_future_mass

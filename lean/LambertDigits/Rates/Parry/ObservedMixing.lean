import LambertDigits.Rates.Parry.MarkovCylinders

/-! # ψ-mixing of actual observed cylinders in a finite Markov presentation -/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace LambertDigits.Rates.Parry
variable {Ω ι A : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [Nonempty ι] [DecidableEq A]

/-- Stationarity of the actual finite mixture, for every iterate. -/
theorem stationary_mixture_map_iterate (μ : Measure Ω) (ν : ι → Measure Ω)
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hinit : μ = cellMixture ν π)
    (hstat : π ᵥ* P = π) {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i)) (n : ℕ) :
    μ.map (T^[n]) = μ := by
  rw [hinit, cellMixture_iterate hP hT htransition hπ n, stationary_pow hstat n]

/-- actual cylinder and future-event masses
satisfy the explicit relative mixing bound. No coding or event law is assumed. -/
theorem observedCylinder_psi_mixing (μ : Measure Ω) (ν : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hinit : μ = cellMixture ν π) (hstat : π ᵥ* P = π)
    {m : ℕ} (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j)
    {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n g : ℕ)
    {F : Set Ω} (hF : MeasurableSet F) :
    |μ.real (observedCylinder T obs w n ∩ (T^[n+g]) ⁻¹' F) -
      μ.real (observedCylinder T obs w n) * μ.real F| ≤
      mixingConstant P π m * mixingRate P π m ^ g *
        μ.real (observedCylinder T obs w n) * μ.real F := by
  have hπ : ∀ i, 0 ≤ π i := fun i => (hπpos i).le
  have hmarg : futureMass π (fun j => (ν j).real F) = μ.real F := by
    rw [hinit, cellMixture_real ν hπ]
    rfl
  have h := past_future_mixing (future := fun j => (ν j).real F) hP hπpos hπsum hstat hm hpos
    (observedWeights_nonneg hP hπ label w n) (fun j => measureReal_nonneg) g
  rw [← observedCylinder_future_mass μ ν hP hπ hinit hT htransition label obs hobs hfiber w n g hF,
    ← observedCylinder_mass μ ν hP hπ hinit hT htransition label obs hobs hfiber w n,
    hmarg] at h
  exact h

/-- The corrected one-sided ψ estimate for genuine future-coordinate events. -/
theorem observedCylinder_psi_upper (μ : Measure Ω) (ν : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hinit : μ = cellMixture ν π) (hstat : π ᵥ* P = π)
    {m : ℕ} (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j)
    {T : Ω → Ω} (hT : Measurable T)
    (htransition : ∀ i, (ν i).map T = cellMixture ν (P i))
    (label : ι → A) (obs : Ω → A)
    (hobs : ∀ i b, (ν i).restrict {x | obs x = b} = if label i = b then ν i else 0)
    (hfiber : ∀ b, MeasurableSet {x | obs x = b}) (w : ℕ → A) (n g : ℕ)
    {F : Set Ω} (hF : MeasurableSet F) :
    μ.real (observedCylinder T obs w n ∩ (T^[n+g]) ⁻¹' F) ≤
      (1 + mixingConstant P π m * mixingRate P π m ^ g) *
        μ.real (observedCylinder T obs w n) * μ.real ((T^[n+g]) ⁻¹' F) := by
  have h := (le_abs_self _).trans
    (observedCylinder_psi_mixing μ ν hP hπpos hπsum hinit hstat hm hpos
      hT htransition label obs hobs hfiber w n g hF)
  have heq : μ.real ((T^[n+g]) ⁻¹' F) = μ.real F := by
    rw [← map_measureReal_apply (hT.iterate (n+g)) hF,
      stationary_mixture_map_iterate μ ν hP (fun i => (hπpos i).le) hinit hstat hT htransition]
  rw [heq]
  nlinarith

end LambertDigits.Rates.Parry

#print axioms LambertDigits.Rates.Parry.observedCylinder_psi_mixing
#print axioms LambertDigits.Rates.Parry.observedCylinder_psi_upper

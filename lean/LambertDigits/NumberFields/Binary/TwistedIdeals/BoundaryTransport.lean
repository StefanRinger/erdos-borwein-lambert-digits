import LambertDigits.NumberFields.Binary.TwistedIdeals.ConeSectors
import LambertDigits.NumberFields.Binary.TwistedIdeals.ScaledEstimate

/-! # Transport of the genuine cone boundary to any fixed real lattice basis -/
noncomputable section
open Set NumberField NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal Pointwise
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed linear coordinate change preserves actual finite Lipschitz charts. -/
theorem linear_preimage_has_lipschitz_boundary
    (e : (Fin (k + 1) → ℝ) ≃L[ℝ] E) (D : Set E)
    (h : ∃ N : ℕ, ∃ L : ℝ≥0, ∃ f : Fin N → (Fin k → ℝ) → E,
      (∀ j, LipschitzOnWith L (f j) (unitBox k)) ∧
      ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ f j x = y) :
    ∃ N : ℕ, ∃ L : ℝ≥0, ∃ f : Fin N → (Fin k → ℝ) → (Fin (k + 1) → ℝ),
      (∀ j, LipschitzOnWith L (f j) (unitBox k)) ∧
      ∀ y ∈ frontier (e ⁻¹' D), ∃ j x, x ∈ unitBox k ∧ f j x = y := by
  obtain ⟨N, L, f, hf, hcov⟩ := h
  refine ⟨N, ‖e.symm.toContinuousLinearMap‖₊ * L, fun j x => e.symm (f j x), ?_, ?_⟩
  · intro j
    exact e.symm.toContinuousLinearMap.lipschitz.comp_lipschitzOnWith (hf j)
  · intro y hy
    have hey : e y ∈ frontier D := by
      have heq : e ⁻¹' frontier D = frontier (e ⁻¹' D) := e.toHomeomorph.preimage_frontier D
      change y ∈ e ⁻¹' frontier D
      rw [heq]
      exact hy
    obtain ⟨j, x, hx, hfx⟩ := hcov (e y) hey
    refine ⟨j, x, hx, ?_⟩
    change e.symm (f j x) = y
    rw [hfx, e.symm_apply_apply]

/-- All actual ideal-lattice coordinate models of a cone sign sector have
one uniform periodic estimate, independent of the period and dilate. -/
theorem coneSector_periodic_lattice_estimate
    (K : Type*) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = k + 1)
    (e : (Fin (k + 1) → ℝ) ≃L[ℝ] mixedSpace K) (s : ConeSigns K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M → ∀ R : ℝ, 0 < R →
      ∀ S : Finset (Fin (k + 1) → ℤ),
      (∀ x : Fin (k + 1) → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ R • (e ⁻¹' coneSector K s)) →
      ∀ w : (Fin (k + 1) → ℤ) → ℝ, (∀ x, |w x| ≤ 1) →
      (∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) →
      |(∑ x ∈ S, w x) - residueMean M w * MeasureTheory.volume.real (e ⁻¹' coneSector K s) * R ^ (k + 1)| ≤
        C * ((M : ℝ) ^ (k + 1) + M * R ^ k) := by
  have hk : Module.finrank ℚ K - 1 = k := by omega
  have hb := coneSector_has_lipschitz_boundary K s
  rw [hk] at hb
  obtain ⟨N, L, f, hf, hcov⟩ := linear_preimage_has_lipschitz_boundary e (coneSector K s) hb
  apply periodic_scaled_lattice_sum_with_main_term _
    ((measurableSet_coneSector K s).preimage e.continuous.measurable) _ L f hf hcov
  exact e.antilipschitz.isBounded_preimage ((isBounded_normLeOne K).subset inter_subset_left)

end LambertDigits.NumberFields.Binary.TwistedIdeals

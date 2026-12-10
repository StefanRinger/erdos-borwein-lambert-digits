import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A direct separating linear form for the concrete stable kernels

The vectors whose normalized matrix orbits tend to zero form a submodule.
It contains all existing stable conjugate sums, but not the actual expanding
power vector. Algebraic separation, already in Mathlib, supplies the required
linear form. No general-matrix spectral theorem is needed for this adapter.
-/

noncomputable section

open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Topology Matrix

namespace LambertDigits.Pisot.Parry

set_option backward.isDefEq.respectTransparency false

section NormalizedNullSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The nullspace of the normalized forward asymptotics is a genuine
submodule, even when no spectral decomposition has been chosen. -/
def normalizedNullSpace (β : ℝ) (E : V ≃ₗ[ℝ] V) : Submodule ℝ V where
  carrier := {x | Tendsto (fun n : ℕ => (β ^ n)⁻¹ • (E ^ n) x) atTop (𝓝 0)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, smul_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    simpa only [Set.mem_ofPred_eq, map_add, smul_add, zero_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    simpa only [Set.mem_ofPred_eq, map_smul, smul_smul, mul_comm, smul_zero]
      using hx.const_smul c

end NormalizedNullSpace

/-- Direct separation of the expanding power vector from all stable
conjugate sums. The hypotheses are only the project's literal Pisot predicate. -/
theorem exists_pisot_stable_linearForm_direct {β : ℝ} (hβ : IsPisot β) :
    ∃ ℓ : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] ℝ,
      ℓ (powerVector (pisotDegree β) β) = 1 ∧
      ∀ m : ℕ, ℓ (pisotStableSums hβ m) = 0 := by
  let E : (Fin (pisotDegree β) → ℝ) ≃ₗ[ℝ] (Fin (pisotDegree β) → ℝ) :=
    integerMatrixEquiv (companionMatrix (minpoly ℤ β))
      (pisot_companionMatrix_det_ne_zero hβ)
  let u : Fin (pisotDegree β) → ℝ := powerVector (pisotDegree β) β
  let H : Submodule ℝ (Fin (pisotDegree β) → ℝ) := normalizedNullSpace β E
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ.1
  have he : E u = β • u := by
    rw [integerMatrixEquiv_apply]
    exact companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1)
      β (minpoly.aeval ℤ β)
  have hu0 : u ≠ 0 := powerVector_ne_zero (pisotDegree_pos_of_isIntegral hβ.2.1) β
  have huconst : (fun n : ℕ => (β ^ n)⁻¹ • (E ^ n) u) = (fun _ : ℕ => u) := by
    funext n
    rw [linearEquiv_pow_apply_of_eq_smul E he, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'), one_smul]
  have hunot : u ∉ H := by
    intro hu
    change Tendsto (fun n : ℕ => (β ^ n)⁻¹ • (E ^ n) u) atTop (𝓝 0) at hu
    rw [huconst] at hu
    exact hu0 (tendsto_nhds_unique tendsto_const_nhds hu)
  have hinv : Tendsto (fun n : ℕ => (β ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) ((inv_lt_one₀ hβ0).mpr hβ.1)
  have hsH (m : ℕ) : pisotStableSums hβ m ∈ H := by
    have hshift (n : ℕ) : (E ^ n) (pisotStableSums hβ m) =
        pisotStableSums hβ (m + n) := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', LinearEquiv.mul_apply, ih, integerMatrixEquiv_apply]
          simpa only [Nat.add_assoc] using pisotStableSums_recurrence hβ (m + n)
    have hs : Tendsto (fun n : ℕ => pisotStableSums hβ (m + n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.add_comm] using
        (pisotStableSums_tendsto_zero hβ).comp (tendsto_add_atTop_nat m)
    change Tendsto (fun n : ℕ => (β ^ n)⁻¹ • (E ^ n) (pisotStableSums hβ m))
      atTop (𝓝 0)
    simp_rw [hshift]
    simpa only [zero_smul] using hinv.smul hs
  obtain ⟨f, hfu, hfH⟩ := H.exists_dual_map_eq_bot_of_notMem hunot inferInstance
  refine ⟨(f u)⁻¹ • f, ?_, ?_⟩
  · change (f u)⁻¹ * f u = 1
    exact inv_mul_cancel₀ hfu
  · intro m
    have hfm : f (pisotStableSums hβ m) = 0 := by
      have hm : f (pisotStableSums hβ m) ∈ H.map f :=
        Submodule.mem_map_of_mem (hsH m)
      rw [hfH] at hm
      exact hm
    simp only [LinearMap.smul_apply, hfm, smul_zero]

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.exists_pisot_stable_linearForm_direct

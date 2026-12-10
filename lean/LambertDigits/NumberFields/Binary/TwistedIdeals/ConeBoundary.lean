import LambertDigits.NumberFields.Binary.TwistedIdeals.ConeCover
import LambertDigits.NumberFields.Binary.TwistedIdeals.CubeFaces

/-! # Finite Lipschitz charts of the actual fundamental-cone boundary -/
noncomputable section
open Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The actual norm-one fundamental cone has finitely many Lipschitz boundary
charts, with parameter dimension exactly one less than the field degree. -/
theorem normLeOne_has_lipschitz_boundary :
    ∃ N : ℕ, ∃ L : ℝ≥0,
    ∃ f : Fin N → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K,
      (∀ j, LipschitzOnWith L (f j) (unitBox (Module.finrank ℚ K - 1))) ∧
      ∀ y ∈ frontier (normLeOne K), ∃ j x,
        x ∈ unitBox (Module.finrank ℚ K - 1) ∧ f j x = y := by
  let k := Module.finrank ℚ K - 1
  have hd : Module.finrank ℚ K = k + 1 := by
    have hp := Module.finrank_pos (R := ℚ) (M := K)
    dsimp [k]
    omega
  let e : Fin (k + 1) ≃ ConeParameter K :=
    Fintype.equivOfCardEq (by simpa [coneParameter_card K] using hd.symm)
  let es := (Fintype.equivFin (ConeSigns K)).symm
  let f : Fin (Fintype.card (ConeSigns K)) → (Fin (k + 1) → ℝ) → mixedSpace K :=
    fun j x => coneCubeMap K (es j) (fun i => x (e.symm i))
  apply exists_lipschitz_boundary_charts_of_cube (normLeOne K) f
  · intro j
    exact (contDiff_coneCubeMap K (es j)).comp (by fun_prop)
  · intro y hy
    obtain ⟨s, u, hu, huy⟩ := closure_normLeOne_cube_cover K hy.1
    refine ⟨es.symm s, fun i => u (e i), ⟨fun i => hu.1 _, fun i => hu.2 _⟩, ?_⟩
    simpa [f] using huy
  · intro j x hx
    exact coneCubeMap_mem_interior K (es j) (fun i => x (e.symm i)) (fun i => hx _)

end LambertDigits.NumberFields.Binary.TwistedIdeals

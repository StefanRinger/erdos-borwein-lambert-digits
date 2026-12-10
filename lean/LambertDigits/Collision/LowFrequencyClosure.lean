import LambertDigits.Collision.LowFrequencyTransfer
import LambertDigits.Collision.PoissonKernelBound

/-! # The low frequency kernel sum uniformly has the unordered Poisson value 1/2

The theorem has exactly the expanded content of the minus low frequency
analysis proposition in the central assumptions file. The only remaining
input is the uniform model lemma of LambertDigits.Arithmetic.Model.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Collision

theorem low_frequency_minus_of_model (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X → ‖deepOmegaContribution X u - (1 / 2 : ℂ)‖ ≤ ε := by
  intro ε hε
  filter_upwards [low_model_transfer_uniform hModell (ε / 2) (half_pos hε),
    poisson_kernel_sum_uniform (ε / 2) (half_pos hε)] with X hMod hPoi
  intro u hu0 hu1
  calc
    _ ≤ ‖deepOmegaContribution X u -
        poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X)‖ +
        ‖poissonKernelSum (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u)) (L₀ X) (H X) -
          (1 / 2 : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hMod u ⟨hu0, hu1⟩) (hPoi u ⟨hu0, hu1⟩)
    _ = ε := by ring

#print axioms low_frequency_minus_of_model

end LambertDigits.Collision

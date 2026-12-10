

import LambertDigits.NumberFields.Galois.ResonanceWindowLattice
import LambertDigits.Partial.ActiveWindowTransfer

/-! # The actual joint window error on the exact r-grid -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def gridError (r : ℕ) (hr : 0 < r) (C L : ℕ) (Y η : ℝ) (H : ℕ)
    (theta : Fin (2 * (r * H) * L) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ WindowLattice.windows r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H L,
      ‖fullWindowChar d r C L Y η s v theta -
        targetKernel (t := t) r C L Y η s v theta‖) /
      (WindowLattice.windows r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H L).card)

theorem gridError_nonneg (r : ℕ) (hr : 0 < r) (C L : ℕ) (Y η : ℝ) (H : ℕ)
    (theta : Fin (2 * (r * H) * L) → ℝ) : 0 ≤ gridError d r hr C L Y η H theta := by
  exact sum_nonneg fun s hs => mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem gridError_le (r : ℕ) (hr : 0 < r) (C L : ℕ) (hL : 0 < L)
    (Y η : ℝ) (H : ℕ) (hH : 0 < H) (theta : Fin (2 * (r * H) * L) → ℝ) :
    gridError d r hr C L Y η H theta ≤ (r : ℝ) * sourceError d r C L Y η (2 * (r * H)) theta := by
  unfold gridError sourceError
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [mul_left_comm (r : ℝ) (initialWeight Y s)]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  exact WindowLattice.mean_error_le r hr (words Y η)
    (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H L hH hL
    (fun v => ‖fullWindowChar d r C L Y η s v theta -
      targetKernel (t := t) r C L Y η s v theta‖) (fun _ => norm_nonneg _)

theorem gridError_tendsto (r : ℕ) (hr : 0 < r) (C L : ℕ) (hL : 0 < L)
    (η : ℝ) (H : ℕ) (hH : 0 < H) {l : Filter ℝ}
    (theta : ℝ → Fin (2 * (r * H) * L) → ℝ)
    (hsource : Tendsto (fun Y => sourceError d r C L Y η (2 * (r * H)) (theta Y)) l (𝓝 0)) :
    Tendsto (fun Y => gridError d r hr C L Y η H (theta Y)) l (𝓝 0) := by
  apply squeeze_zero (fun Y => gridError_nonneg d r hr C L Y η H (theta Y))
    (fun Y => gridError_le d r hr C L hL Y η H hH (theta Y))
  simpa only [mul_zero] using hsource.const_mul (r : ℝ)

#print axioms gridError_le
#print axioms gridError_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveWindowTransfer

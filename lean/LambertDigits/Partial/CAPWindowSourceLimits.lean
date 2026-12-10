

import LambertDigits.NumberFields.Galois.ResonanceWindowJensen
import LambertDigits.Partial.ActiveGridWindowTransfer
import LambertDigits.Partial.CAPWindowGrid
import LambertDigits.Partial.CAPWindowNormalization

/-! # Complete CAP-window laws on common logarithmic scales -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveWindowTransfer PartiallyActiveWindow PartiallyActiveMarkField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cap_phase_error_eq_gridError (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L) (H : ℕ) (hH : 0 < H) (h : ℤ) (Y : ℝ) :
    WindowJensen.error (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L (r * H) m))
      (fun ψ => CAPWindow.windowExp t r c L ψ.val
        (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)) =
      gridError d.activeOmegaData r hr C L Y (1 / 2) H
        (CAPWindow.theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)) := by
  unfold WindowJensen.error gridError
  apply sum_congr rfl
  intro s hs
  congr 1
  rw [WindowLattice.sum_windows r hr _ _ _ H L hH hL,
    WindowLattice.windows_card r hr _ _ _ H L hH hL, Nat.cast_mul]
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro x hx
  rw [CAPWindow.fullWindowChar_fromPair, WindowJensen.class_sum_eq_probe,
    CAPWindow.targetKernel_fromPair]
  rfl

/-- The unnormalized phase test retains its exact original mass 1/q. -/
theorem cap_phase_limit_of_sourceError (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L) (H : ℕ) (hH : 0 < H) (h : ℤ)
    (Ys : Set ℝ)
    (hsource : Tendsto (fun Y => sourceError d.activeOmegaData r C L Y (1 / 2)
      (2 * (r * H))
      (CAPWindow.theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)))
      (atTop ⊓ 𝓟 Ys) (𝓝 0)) (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (d.capWindowPhaseTest sites k hk r L ψ.val h (r * H)))
      (atTop ⊓ 𝓟 Ys)
      (𝓝 (CAPWindow.windowExp t r c L ψ.val
        (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H) /
          (LambertDigits.Binary.phasePeriod r t : ℂ))) := by
  have hg := gridError_tendsto d.activeOmegaData r hr C L hL (1 / 2) H hH
    (fun _ => CAPWindow.theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)) hsource
  have he : Tendsto (fun Y => WindowJensen.error
      (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L (r * H) m))
      (fun ψ => CAPWindow.windowExp t r c L ψ.val
        (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)))
      (atTop ⊓ 𝓟 Ys) (𝓝 0) :=
    hg.congr (fun Y => (d.cap_phase_error_eq_gridError sites k hk r C L hr hL H hH h Y).symm)
  exact WindowJensen.phase_scale_tendsto (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C H
    (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L (r * H) m))
    (fun m => by simp only [LambertDigits.Digits.Laws.norm_phaseChar]; norm_num)
    (fun ψ => CAPWindow.windowExp t r c L ψ.val
      (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)) Ys he ψ

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.cap_phase_error_eq_gridError
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.cap_phase_limit_of_sourceError

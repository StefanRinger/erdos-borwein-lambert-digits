import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointCharacterGrid
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointRestoration
import LambertDigits.NumberFields.Galois.ResonanceWindowJensen
import LambertDigits.NumberFields.Binary.Law.UnitWindowApproximation

/-! # The original Ex_R: fixed phases and ordinary U-window scales

The sole excess input is the original excess aggregated by U modulo B^R.
The norm stays inside the word mean until undilation; the initial phase
has its exactly established mass 1/q.
-/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open PartiallyActiveUWindowTransfer
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem unit_phase_error_le_sourceError (r C R : ℕ) (hr : 0 < r)
    (H : ℕ) (hH : 0 < H) (h : ℤ) (Y : ℝ) :
    WindowJensen.error (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R (r * H) m))
      (fun ψ => UnitCircle.windowExp d r R ψ.val h (r * H)) ≤
      (r : ℝ) * sourceError d r C R Y (1 / 2) (2 * (r * H))
        (UnitCircle.theta (c := c) r R h (r * H)) := by
  let θ := UnitCircle.theta (c := c) r R h (r * H)
  let F := LambertDigits.Probability.Coupling.toCore (PartiallyActiveUField.modelFamily d r C R Y (1 / 2))
  let e := fun s v => ‖fullWindowChar d r C R Y (1 / 2) s v θ -
    targetKernel d r C R Y (1 / 2) s v θ‖
  have he : WindowJensen.error (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R (r * H) m))
      (fun ψ => UnitCircle.windowExp d r R ψ.val h (r * H)) =
      ∑ s, initialWeight Y s *
        ((∑ v ∈ WindowLattice.windows r hr (words Y (1 / 2))
          (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R), e s v) /
          (WindowLattice.windows r hr (words Y (1 / 2))
            (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R)).card) := by
    unfold WindowJensen.error
    apply sum_congr rfl
    intro s hs
    congr 1
    rw [WindowLattice.sum_windows r hr _ _ _ H ((c ^ r) ^ R) hH (PartiallyActiveUField.modulus_pos d r R),
      WindowLattice.windows_card r hr _ _ _ H ((c ^ r) ^ R) hH (PartiallyActiveUField.modulus_pos d r R), Nat.cast_mul]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro x hx
    dsimp only [e, θ]
    rw [fullWindowChar_fromPair, WindowJensen.class_sum_eq_probe]
    have hk := UnitCircle.targetKernel_fromPair d r C R H hr Y (1 / 2) s a x F h
    change targetKernel d r C R Y (1 / 2) s
      (WindowLattice.fromPair r hr (words Y (1 / 2))
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x)
      (UnitCircle.theta (c := c) r R h (r * H)) = _ at hk
    rw [hk]
    rfl
  rw [he]
  unfold sourceError
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [mul_left_comm (r : ℝ) (initialWeight Y s)]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  exact WindowLattice.mean_error_le r hr (words Y (1 / 2))
    (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) hH
    (PartiallyActiveUField.modulus_pos d r R) (e s) (fun _ => norm_nonneg _)

theorem unit_phase_window_limit (r C R : ℕ) (hr : 0 < r)
    (H : ℕ) (hH : 0 < H) (h : ℤ)
    (hsource : Tendsto (fun Y => sourceError d r C R Y (1 / 2) (2 * (r * H))
      (UnitCircle.theta (c := c) r R h (r * H))) atTop (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (d.unitFourierWindowMean r R ψ.val h (r * H)) atTop
      (𝓝 (UnitCircle.windowExp d r R ψ.val h (r * H))) := by
  let f := fun m => LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R (r * H) m)
  let z := fun ψ : Fin (LambertDigits.Binary.phasePeriod r t) => UnitCircle.windowExp d r R ψ.val h (r * H)
  have hq := LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t
  have he : Tendsto (fun Y => WindowJensen.error hq C Y H f z) atTop (𝓝 0) := by
    apply squeeze_zero (fun Y => ?_) (fun Y => unit_phase_error_le_sourceError d r C R hr H hH h Y)
      (by simpa only [mul_zero] using hsource.const_mul (r : ℝ))
    unfold WindowJensen.error
    exact sum_nonneg fun s hs => mul_nonneg (initial_weight_nonneg Y s)
      (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hp := WindowJensen.phase_scale_tendsto hq C H f
    (fun m => by simp only [f, LambertDigits.Digits.Laws.norm_phaseChar]; norm_num) z Set.univ
    (by simpa only [Filter.principal_univ, inf_top_eq] using he) ψ
  have hp' : Tendsto (LambertDigits.Digits.Laws.scaleMean (WindowJensen.phaseTest (LambertDigits.Binary.phasePeriod r t) ψ.val f))
      atTop (𝓝 (z ψ / (LambertDigits.Binary.phasePeriod r t : ℂ))) := by
    simpa only [Filter.principal_univ, inf_top_eq] using hp
  have hh := hp'.const_mul (LambertDigits.Binary.phasePeriod r t : ℂ)
  rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (LambertDigits.Binary.phasePeriod r t : ℂ) ≠ 0)] at hh
  apply hh.congr
  intro Y
  unfold unitFourierWindowMean LambertDigits.Digits.Laws.scaleMean WindowJensen.phaseTest LambertDigits.Binary.phasePositions
  rw [sum_filter]
  dsimp only [f]
  ring

/-- The original all-scale Ex_R yields the original q/Y-normalized
window law, for every fixed phase and every positive cofinal width. -/
theorem unitFourierWindowMean_tendsto_of_paperExcess (r : ℕ) (hr : 0 < r)
    (R : ℕ) (hR : 0 < R) (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (h : ℤ) (H : ℕ) (hH : 0 < H)
    (hex : Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    Tendsto (d.unitFourierWindowMean r R ψ h (r * H)) atTop
      (𝓝 (UnitCircle.windowExp d r R ψ h (r * H))) := by
  obtain ⟨C₀,hC₀⟩ := exists_nat_ge ((d.initialExponent : ℝ) + d.C)
  let C := max C₀ (2 * (t * DataSourceModel.bound d))
  have hC : (d.initialExponent : ℝ) + d.C ≤ C :=
    hC₀.trans (by exact_mod_cast le_max_left C₀ (2 * (t * DataSourceModel.bound d)))
  have htC : 2 * (t * DataSourceModel.bound d) ≤ C := le_max_right _ _
  apply unit_phase_window_limit d r C R hr H hH h _ ⟨ψ,hψ⟩
  exact joint_windows_of_paperExcess d hr C R hR hC htC le_rfl hex
    (2 * (r * H)) (by positivity)
    (fun _ => UnitCircle.theta (c := c) r R h (r * H))

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

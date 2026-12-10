import LambertDigits.NumberFields.Galois.ResonanceNaturalWords
import LambertDigits.NumberFields.Galois.ScalesClosure

/-!
# Circle-law conclusion on all scales from the actual local truncations

The filter remains `atTop` throughout. The existing uniform series error
and actual model convergence permit passage to the limit without selecting
good scales. The inputs are actual circle laws on all scales for the local
truncations; no collision hypothesis is asserted.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary LambertDigits.Digits.Laws
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem allScaleLaw_of_diagonalCut_allScaleLaws (r : ℕ) (hr : 1 ≤ r)
    (hFinite : ∀ n : ℕ, (d.diagonalCut (n + d.cutoffOffset)).allScaleLaw r) :
    d.allScaleLaw r := by
  intro ψ hψ
  apply finiteMeasure_tendsto_of_circleFourier
  intro h
  let α := LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff
  let αn : ℕ → ℝ := fun n => LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r)
    (d.diagonalCut (n + d.cutoffOffset)).factors.coeff
  let q := phasePeriod r t
  let P : ℕ → ℕ := fun n => n + d.cutoffOffset + 1
  have hP : Tendsto P atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat d.cutoffOffset)
  obtain ⟨K, _, hbound⟩ := d.exists_active_phase_truncation_bound r hr h
  let err : ℕ → ℝ := fun n => K * Real.sqrt
    (dStarMomentConstant d.factors.S₀ * badTypeError (P n) (2 * P n))
  let rest : ℝ → ℝ := fun Y => (q : ℝ) * d.activeArithmeticTailBound r h Y
  have he : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Function.comp_def, mul_zero, Real.sqrt_zero] using
      (((badTypeError_diagonal_tendsto_zero.comp hP).const_mul
        (dStarMomentConstant d.factors.S₀)).sqrt).const_mul K
  have hrst : Tendsto rest atTop (𝓝 0) := by
    simpa only [rest, mul_zero] using
      (d.activeArithmeticTailBound_tendsto r h).const_mul (q : ℝ)
  have hmodel := (d.diagonalCut_circleLaw_tendsto r hr ψ).comp
    (tendsto_add_atTop_nat d.cutoffOffset)
  have hcut (n : ℕ) :
      Tendsto (phaseFourierScaleMean (c ^ r) q ψ (αn n) h) atTop
        (𝓝 (circleFourier ((d.diagonalCut (n + d.cutoffOffset)).circleLaw r ψ) h)) := by
    apply (circleFourier_tendsto_of_weak (hFinite n ψ hψ) h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact circleFourier_phaseEmpirical _ _ _ _ hY h
  have hresult := tendsto_of_cutoff_approximation
    (phaseFourierScaleMean (c ^ r) q ψ α h)
    (fun n => phaseFourierScaleMean (c ^ r) q ψ (αn n) h)
    (fun n => circleFourier ((d.diagonalCut (n + d.cutoffOffset)).circleLaw r ψ) h)
    (circleFourier (d.circleLaw r ψ) h) err rest hcut
    (circleFourier_tendsto_of_weak hmodel h) he hrst (by
      intro n
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      exact hbound (P n) (2 * P n) (by dsimp [P, cutoffOffset]; omega)
        (d.cutoffOffset_covers n) ψ Y hY)
  apply hresult.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (circleFourier_phaseEmpirical _ _ _ _ hY h).symm

theorem naturalWordLaws_of_diagonalCut_allScaleLaws (r : ℕ) (hr : 1 ≤ r)
    (hFinite : ∀ n : ℕ, (d.diagonalCut (n + d.cutoffOffset)).allScaleLaw r) :
    d.naturalWordLaw r ∧ d.unrestrictedNaturalWordLaw r :=
  d.natural_word_laws_from_all_scale_circle_limit hr
    (d.allScaleLaw_of_diagonalCut_allScaleLaws r hr hFinite)

#print axioms allScaleLaw_of_diagonalCut_allScaleLaws
#print axioms naturalWordLaws_of_diagonalCut_allScaleLaws
end LambertDigits.NumberFields.Galois.PartiallyActiveData

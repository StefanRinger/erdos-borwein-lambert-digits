import LambertDigits.NumberFields.Galois.TruncatedCircleModel
import LambertDigits.NumberFields.Galois.SeriesTruncation
import LambertDigits.Binary.ScalesDiagonal
import LambertDigits.Binary.LimitPassage

/-!
# The actual passage from finite local data to the full series

The common set of scales with full logarithmic density is chosen by
the existing measurable diagonal theorem. All arithmetic and model errors
of the partially active data are established in the imported adapters.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary LambertDigits.Digits.Laws
variable {c t : ℕ} (d : PartiallyActiveData c t)

def cutoffOffset : ℕ := d.factors.S₀.sup id + 2

theorem cutoffOffset_covers (n : ℕ) :
    ∀ p ∈ d.factors.S₀, p ≤ n + d.cutoffOffset + 1 := by
  intro p hp
  have hb : p ≤ d.factors.S₀.sup id := Finset.le_sup (f := id) hp
  unfold cutoffOffset
  omega

/-- Only the fixed finite-cut laws remain as input; the entire outer limit is proved. -/
theorem scaleLaw_of_diagonalCut_laws (r : ℕ) (hr : 1 ≤ r)
    (hFinite : ∀ n : ℕ, (d.diagonalCut (n + d.cutoffOffset)).scaleLaw r) :
    d.scaleLaw r := by
  choose 𝒴 h𝒴 hlim using hFinite
  obtain ⟨𝒵, h𝒵, hsub⟩ := exists_common_logFull_subscale 𝒴 h𝒴
  refine ⟨𝒵, h𝒵, ?_⟩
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
  obtain ⟨K, hK, hbound⟩ := d.exists_active_phase_truncation_bound r hr h
  let err : ℕ → ℝ := fun n => K * Real.sqrt
    (dStarMomentConstant d.factors.S₀ * badTypeError (P n) (2 * P n))
  let rest : ℝ → ℝ := fun Y => (q : ℝ) * d.activeArithmeticTailBound r h Y
  have he : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Function.comp_def, mul_zero, Real.sqrt_zero] using
      (((badTypeError_diagonal_tendsto_zero.comp hP).const_mul
        (dStarMomentConstant d.factors.S₀)).sqrt).const_mul K
  have hrst : Tendsto rest (atTop ⊓ 𝓟 𝒵) (𝓝 0) := by
    simpa only [rest, mul_zero] using
      ((d.activeArithmeticTailBound_tendsto r h).const_mul (q : ℝ)).mono_left
        (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)
  have hmodel := ((d.diagonalCut_circleLaw_tendsto r hr ψ).comp
    (tendsto_add_atTop_nat d.cutoffOffset))
  have hresult := tendsto_of_cutoff_approximation
    (phaseFourierScaleMean (c ^ r) q ψ α h)
    (fun n => phaseFourierScaleMean (c ^ r) q ψ (αn n) h)
    (fun n => circleFourier ((d.diagonalCut (n + d.cutoffOffset)).circleLaw r ψ) h)
    (circleFourier (d.circleLaw r ψ) h) err rest
    (fun n => tendsto_on_common_subscale
      (phase_fourier_limit_of_weak _ _ _ _ (hlim n ψ hψ) h) (hsub n))
    (circleFourier_tendsto_of_weak hmodel h) he hrst (by
      intro n
      filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono
        (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)] with Y hY
      exact hbound (P n) (2 * P n) (by dsimp [P, cutoffOffset]; omega)
        (d.cutoffOffset_covers n) ψ Y hY)
  apply hresult.congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)] with Y hY
  exact (circleFourier_phaseEmpirical _ _ _ _ hY h).symm

#print axioms scaleLaw_of_diagonalCut_laws
end LambertDigits.NumberFields.Galois.PartiallyActiveData

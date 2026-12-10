import LambertDigits.NumberFields.Binary.Law.UnitWindowApproximation
import LambertDigits.NumberFields.Binary.Law.UnitCircleAggregation
import LambertDigits.NumberFields.Binary.Law.ResonanceNaturalWords
import LambertDigits.Binary.LimitPassage

/-! # The original circle at all scales from the actual U-residue windows -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter MeasureTheory LambertDigits.Binary
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the actual circle-law conclusion.
-/
theorem allScaleLaw_of_unit_window_limits (r : ℕ) (hr : 0 < r)
    (hwindow : ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ h : ℤ, ∀ H : ℕ, 0 < H →
      Tendsto (d.unitFourierWindowMean r H ψ h (r * H)) atTop
        (𝓝 (UnitCircle.windowExp d r H ψ h (r * H)))) :
    d.allScaleLaw r := by
  intro ψ hψ
  apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨K, hK, happ⟩ := d.exists_unitFourierWindow_approximation r hr h
  let width : ℕ → ℕ := fun n => r * (n + 1)
  have hw : Tendsto width atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop M] with n hn
    dsimp only [width]
    nlinarith
  have hc : (1 : ℝ) < c := by exact_mod_cast (by have := d.two_le_c; omega : 1 < c)
  have hpow : Tendsto (fun J : ℕ => ((c : ℝ)⁻¹) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hc)
  have herr : Tendsto (fun n : ℕ => K * ((c : ℝ)⁻¹) ^ width n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hpow.comp hw).const_mul K
  have hmodel := UnitCircle.windowExp_tendsto d hr ψ h
    (fun n => n + 1) width hw (Eventually.of_forall (fun n => le_rfl))
  have hresult := tendsto_of_cutoff_approximation
    (phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) h)
    (fun n => d.unitFourierWindowMean r (n + 1) ψ h (width n))
    (fun n => UnitCircle.windowExp d r (n + 1) ψ h (width n))
    (LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) h)
    (fun n => K * ((c : ℝ)⁻¹) ^ width n) (d.capFourierTailBound r h)
    (fun n => hwindow ψ hψ h (n + 1) (by omega)) hmodel herr
    (d.capFourierTailBound_tendsto r hr h)
    (fun n => happ (n + 1) (width n) le_rfl ψ)
  apply hresult.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (circleFourier_phaseEmpirical (c ^ r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) hY h).symm

#print axioms allScaleLaw_of_unit_window_limits
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

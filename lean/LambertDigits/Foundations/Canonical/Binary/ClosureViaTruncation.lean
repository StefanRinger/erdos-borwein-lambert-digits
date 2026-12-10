import LambertDigits.Foundations.Canonical.Binary.Assumptions
import LambertDigits.Foundations.Canonical.Binary.PhasesTruncation
import LambertDigits.Binary.ScalesDiagonal
import LambertDigits.Binary.LimitPassage
import LambertDigits.Foundations.Canonical.Binary.ModelTruncation

/-!
# From finite marked laws to the complete general-local scale law

The only arithmetic input here is the finite-code circle law for each fixed
cutoff. The full model limit and the uniform arithmetic error are proved.
A measurable diagonal produces one common logarithmically full scale set.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- The full arithmetic scale law follows from the finite-data laws, using
both actual truncation estimates and the already proved scale diagonal. -/
theorem generalScaleLaw_of_cutoff_laws {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hFinite : FiniteCodeCircleLaws (r := r) d) : generalScaleLaw (r := r) d := by
  let P₀ := d.S₀.sup id + 2
  let P : ℕ → ℕ := fun n => n + P₀
  have hP : Tendsto P atTop atTop := tendsto_add_atTop_nat P₀
  have hP2 (n : ℕ) : 2 ≤ P n := by dsimp [P, P₀]; omega
  have hSP (n : ℕ) : ∀ p ∈ d.S₀, p ≤ P n := by
    intro p hp
    have hs : p ≤ d.S₀.sup id := Finset.le_sup (f := id) hp
    dsimp [P, P₀]
    omega
  have hcuts (n : ℕ) : generalScaleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) :=
    hFinite (P n) (2 * P n) (hP2 n) (by have := hP2 n; omega) (hSP n)
  choose 𝒴 h𝒴 hlim using hcuts
  obtain ⟨𝒵, h𝒵, hsub⟩ := exists_common_logFull_subscale 𝒴 h𝒴
  refine ⟨𝒵, h𝒵, ?_⟩
  intro ψ hψ
  apply finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨K, hK, hbound⟩ := exists_phase_arithmetic_truncation_bound d hc hr h
  have hcut (n : ℕ) :
      Tendsto (phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff) h)
        (atTop ⊓ 𝓟 𝒵)
        (𝓝 (circleFourier (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ) h)) :=
    tendsto_on_common_subscale
      (phase_fourier_limit_of_weak _ _ _ _ (hlim n ψ hψ) h) (hsub n)
  have hz : Tendsto
      (fun n : ℕ => circleFourier
        (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ) h)
      atTop (𝓝 (circleFourier (proxyCircleLaw (r := r) d ψ) h)) := by
    simpa only [Function.comp_def] using circleFourier_tendsto_of_weak
      ((proxyCircleLaw_cut_diagonal_tendsto d hc hr ht ψ).comp hP) h
  have herr : Tendsto
      (fun n : ℕ => K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError (P n) (2 * P n)))
      atTop (𝓝 0) := by
    have hh := (((badTypeError_diagonal_tendsto_zero.comp hP).const_mul
      (dStarMomentConstant d.S₀)).sqrt).const_mul K
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using hh
  have hrest : Tendsto
      (fun Y : ℝ => (phasePeriod r t : ℝ) * arithmeticTailBound (r := r) d h Y)
      (atTop ⊓ 𝓟 𝒵) (𝓝 0) := by
    simpa only [mul_zero] using ((arithmeticTailBound_tendsto (r := r) d h).const_mul
      (phasePeriod r t : ℝ)).mono_left (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)
  have happrox (n : ℕ) : ∀ᶠ Y in atTop ⊓ 𝓟 𝒵,
      ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) h Y -
        phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff) h Y‖ ≤
      K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError (P n) (2 * P n)) +
        (phasePeriod r t : ℝ) * arithmeticTailBound (r := r) d h Y := by
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)] with Y hY
    exact hbound (P n) (2 * P n) (hSP n) ψ Y hY
  have hf := tendsto_of_cutoff_approximation
    (phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) h)
    (fun n => phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff) h)
    (fun n => circleFourier (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ) h)
    (circleFourier (proxyCircleLaw (r := r) d ψ) h)
    (fun n => K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError (P n) (2 * P n)))
    (fun Y => (phasePeriod r t : ℝ) * arithmeticTailBound (r := r) d h Y)
    hcut hz herr hrest happrox
  apply hf.congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒵 ≤ atTop)] with Y hY
  exact (circleFourier_phaseEmpirical _ _ _ _ hY h).symm

/-- The original full arithmetic obligation is reduced to the finite-code input. -/
theorem arithmetic_closure_of_finite_connection
    (hFinite : finiteEncodingConnection) : arithmeticClosure := by
  intro hImport c r t hc hr ht d
  exact generalScaleLaw_of_cutoff_laws d hc hr ht (hFinite hImport c r t hc hr ht d)

#print axioms generalScaleLaw_of_cutoff_laws
#print axioms arithmetic_closure_of_finite_connection

end LambertDigits.Binary

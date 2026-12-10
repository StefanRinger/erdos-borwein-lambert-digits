import LambertDigits.Partial.CAPWindowLimits
import LambertDigits.NumberFields.Galois.ResonanceNaturalWords
import LambertDigits.Binary.LimitPassage

/-! Natural circle laws for each actual
finite local cut. These elementary finite-window limit passages need
no outer diagonal cutoff transport. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
namespace LambertDigits.Partial
open LambertDigits.NumberFields.Galois LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), natural circle law of
the actual local cut from its simultaneous CAP-window limits.
-/
theorem cutAllScaleLawOfWindowLimits (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hr : 1 ≤ r) (hL : 0 < L)
    (hperiod : d.cutPeriod sites k ∣ L)
    (hwindow : ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ h : ℤ, ∀ H : ℕ, 0 < H →
      Tendsto (d.capFourierWindowMean sites k hk r L ψ h (r * H)) atTop
        (𝓝 (CAPWindow.windowExp t r c L ψ
          (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)))) :
    (d.cut sites k hk).allScaleLaw r := by
  intro ψ hψ
  apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨b, K, _hK, happ⟩ := d.exists_capFourierWindow_approximation
    sites hprime k hk r L (by omega) hL hperiod h
  let width : ℕ → ℕ := fun n => r * (n + b + 1)
  have hw : Tendsto width atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop M] with n hn
    dsimp only [width]
    nlinarith
  have hwidth (n : ℕ) : b ≤ width n := by dsimp [width]; nlinarith
  have hc : (1 : ℝ) < c := by exact_mod_cast (by have := d.two_le_c; omega : 1 < c)
  have hpow : Tendsto (fun J : ℕ => ((c : ℝ)⁻¹) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hc)
  have herr : Tendsto (fun n : ℕ => K * ((c : ℝ)⁻¹) ^ width n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hpow.comp hw).const_mul K
  have hmodel := (d.cap_windowExp_tendsto sites hprime k hk hr L hL hperiod ψ h).comp hw
  have hresult := tendsto_of_cutoff_approximation
    (phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) h)
    (fun n => d.capFourierWindowMean sites k hk r L ψ h (width n))
    (fun n => CAPWindow.windowExp t r c L ψ
      (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (width n))
    (LambertDigits.Digits.Laws.circleFourier ((d.cut sites k hk).circleMeasure r ψ) h)
    (fun n => K * ((c : ℝ)⁻¹) ^ width n) (d.capFourierTailBound r h)
    (fun n => hwindow ψ hψ h (n + b + 1) (by omega)) hmodel herr
    (d.capFourierTailBound_tendsto r (by omega) h)
    (fun n => happ (width n) (hwidth n) ψ)
  apply hresult.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (circleFourier_phaseEmpirical (c ^ r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k hk).factors.coeff) hY h).symm

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual finite local
cut has its original circle law from the sole high-frequency input.
The fixed source period is chosen before the all-scale limit.
-/
theorem cutAllScaleLawOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    (sites : Finset ℕ) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    (d.cut sites k hk).allScaleLaw r := by
  let L := r * d.cutPeriod sites k
  have hr0 : 0 < r := by omega
  have hL : 0 < L := Nat.mul_pos hr0 (d.cutPeriod_pos sites hprime k)
  have hperiod : d.cutPeriod sites k ∣ L := dvd_mul_left _ _
  have htL : t ∣ L := (d.t_dvd_cutPeriod sites k).trans hperiod
  have hrL : r ∣ L := dvd_mul_right _ _
  apply cutAllScaleLawOfWindowLimits d sites hprime k hk r L hr hL hperiod
  exact capWindowLimitsOfHighInput d hhigh sites k hk r L hr0 hL htL hrL

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual finite local
cut has its original natural circle law at every real scale.
-/
theorem cutAllScaleLawOfPartialAS
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    (sites : Finset ℕ) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    (d.cut sites k hk).allScaleLaw r :=
  cutAllScaleLawOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    sites hprime k hk r hr

end LambertDigits.Partial

#print axioms LambertDigits.Partial.cutAllScaleLawOfWindowLimits
#print axioms LambertDigits.Partial.cutAllScaleLawOfHighInput
#print axioms LambertDigits.Partial.cutAllScaleLawOfPartialAS

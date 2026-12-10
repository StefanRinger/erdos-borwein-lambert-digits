import LambertDigits.Certificates.NaturalData
import LambertDigits.Foundations.Canonical.Binary.FiniteCircleAssembler
import LambertDigits.Foundations.Canonical.Binary.ClosureViaTruncation
import LambertDigits.Foundations.Canonical.Binary.NaturalWordSequences
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle

/-! # All-scale circle and natural-word transfer from finite marked windows

The two approximation arguments retain `atTop` throughout. The arithmetic
input is the finite-window law, not the desired circle law. All geometric,
model and arithmetic truncation estimates are the existing proved lemmas.
This transfer is valid for arbitrary r and t; the separate arithmetic
identification of the paper's excess is not included in its hypotheses.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Digits.Laws

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- All-scale finite marked windows give the all-scale cutoff circle law. -/
theorem circle_cut_all_scales_of_finite_windows {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {sites : Finset ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites)
    (k : ℕ) (hhit : FiniteProxyHittingAllScales (r := r) d sites k)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) :
    Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut sites k).coeff)) atTop
      (𝓝 (proxyCircleLaw (r := r) (d.cut sites k) ψ)) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨b, K, hK, happ⟩ := exists_finiteProxyWindow_approximation d sites k hc hr ht hS h
  have hB : 2 ≤ c^r := hc.trans (Nat.le_self_pow (by omega) c)
  have hBr : (1 : ℝ) < (c^r : ℕ) := by exact_mod_cast (by omega : 1 < c^r)
  have hpow : Tendsto (fun J : ℕ => (((c^r : ℕ) : ℝ)⁻¹)^J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hBr)
  have herr : Tendsto (fun n : ℕ => K * (((c^r : ℕ) : ℝ)⁻¹)^(n+b)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hpow.comp (tendsto_add_atTop_nat b)).const_mul K
  have hlim : Tendsto (phaseFourierScaleMean (c^r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff) h) atTop
      (𝓝 (circleFourier (proxyCircleMeasure (r := r) (d.cut sites k) ψ) h)) := by
    apply tendsto_of_cutoff_approximation
      _ (fun n => finiteProxyFourierWindowMean (r := r) d sites k ψ h (n+b))
      (fun n => finiteProxyFourierWindowLimit (r := r) d sites k ψ h (n+b)) _
      (fun n => K * (((c^r : ℕ) : ℝ)⁻¹)^(n+b)) (finiteProxyFarTailBound (r := r) d h)
    · intro n
      exact hhit ψ hψ (Ioc (-((n+b : ℕ) : ℤ)) ((n+b : ℕ) : ℤ))
        (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val)
    · exact (finiteProxyFourierWindowLimit_tendsto d hc hr ht hprime hS k ψ h).comp
        (tendsto_add_atTop_nat b)
    · exact herr
    · exact finiteProxyFarTailBound_tendsto (r := r) d h
    · intro n
      exact happ (n+b) (by omega) ψ
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (circleFourier_phaseEmpirical (c^r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff) hY h).symm

/-- All finite encodings on all scales imply the original all-scale circle law.
No diagonal restriction of the scale filter is introduced. -/
theorem circle_all_scales_of_finite_windows {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfinite : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingAllScales (r := r) d P.primesLE k)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) :
    Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
      (𝓝 (proxyCircleLaw (r := r) d ψ)) := by
  let P₀ := d.S₀.sup id + 2
  let P : ℕ → ℕ := fun n => n + P₀
  have hP : Tendsto P atTop atTop := tendsto_add_atTop_nat P₀
  have hP2 (n : ℕ) : 2 ≤ P n := by dsimp [P, P₀]; omega
  have hSP (n : ℕ) : ∀ p ∈ d.S₀, p ≤ P n := by
    intro p hp
    have hs : p ≤ d.S₀.sup id := Finset.le_sup (f := id) hp
    dsimp [P, P₀]
    omega
  have hcuts (n : ℕ) : Tendsto
      (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff)) atTop
      (𝓝 (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ)) := by
    apply circle_cut_all_scales_of_finite_windows d hc hr ht
      (fun p hp => Nat.prime_of_mem_primesLE hp)
      (fun p hp => Nat.mem_primesLE.mpr ⟨hSP n p hp, d.S₀_prime p hp⟩) (2 * P n)
    · exact hfinite (P n) (2 * P n) (hP2 n) (by have := hP2 n; omega) (hSP n)
    · exact hψ
  apply finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨K, hK, hbound⟩ := exists_phase_arithmetic_truncation_bound d hc hr h
  have hcut (n : ℕ) : Tendsto
      (phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff) h) atTop
      (𝓝 (circleFourier (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ) h)) := by
    apply (circleFourier_tendsto_of_weak (hcuts n) h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact circleFourier_phaseEmpirical _ _ _ _ hY h
  have hz : Tendsto
      (fun n : ℕ => circleFourier
        (proxyCircleLaw (r := r) (d.cut (P n).primesLE (2 * P n)) ψ) h) atTop
      (𝓝 (circleFourier (proxyCircleLaw (r := r) d ψ) h)) := by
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
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((arithmeticTailBound_tendsto (r := r) d h).const_mul
      (phasePeriod r t : ℝ))
  have happrox (n : ℕ) : ∀ᶠ Y in atTop,
      ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) h Y -
        phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut (P n).primesLE (2 * P n)).coeff) h Y‖ ≤
      K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError (P n) (2 * P n)) +
        (phasePeriod r t : ℝ) * arithmeticTailBound (r := r) d h Y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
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
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  exact (circleFourier_phaseEmpirical _ _ _ _ hY h).symm

/-- Natural word frequencies after the proved all-scale arithmetic transfer. -/
theorem natural_words_of_finite_windows {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfinite : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingAllScales (r := r) d P.primesLE k) :
    ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ,
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) :=
  general_natural_word_law hc d (generalModelProperties_proved d hc hr ht)
    (circle_all_scales_of_finite_windows d hc hr ht hfinite)

/-- The unrestricted natural frequency is the average of the original phase laws. -/
theorem unrestricted_natural_words_of_finite_windows {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfinite : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingAllScales (r := r) d P.primesLE k) (L v : ℕ) :
    Tendsto (wordNaturalFrequency (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ))) := by
  apply word_natural_limit_of_phase_limits (phasePeriod_pos (r := r) ht)
  intro ψ
  exact natural_words_of_finite_windows d hc hr ht hfinite ψ.val ψ.isLt L v

#print axioms circle_cut_all_scales_of_finite_windows
#print axioms circle_all_scales_of_finite_windows
#print axioms natural_words_of_finite_windows
#print axioms unrestricted_natural_words_of_finite_windows

end LambertDigits.Certificates

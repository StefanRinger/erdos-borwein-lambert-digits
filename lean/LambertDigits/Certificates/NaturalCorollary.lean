import LambertDigits.Certificates.NaturalLimitPassages
import LambertDigits.Certificates.NaturalPaperInput
import LambertDigits.Certificates.NaturalPureInput
import LambertDigits.Sieve.Endpoints

/-!
# The conditional natural corollary with the original phases

The result records the all-scale circle law, the natural frequency in each
original phase, and its unrestricted phase average. The general theorem uses
the proved original-slope arithmetic input under exactly the paper's
aggregated positive excess, with no additional finite-window contract.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding LambertDigits.Digits.Laws

/-- The three literal conclusions of `cor:res-general-natural-conditional`.
The digit law is reflected precisely when the original real series is negative. -/
def GeneralNaturalConclusion {c r t : ℕ} (d : GeneralLocalData (c ^ t)) : Prop :=
  (∀ ψ : ℕ, ψ < phasePeriod r t →
    Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
      (𝓝 (proxyCircleLaw (r := r) d ψ))) ∧
  (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ,
    Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
        (proxyCircleLaw (r := r) d ψ))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))) ∧
  (∀ L v : ℕ,
    Tendsto (wordNaturalFrequency (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ))))

/-- Every arithmetic finite window on every scale supplies all three
conclusions, with no logarithmic restriction of the scale filter. -/
theorem generalNaturalConclusion_of_finite_windows {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfinite : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingAllScales (r := r) d P.primesLE k) :
    GeneralNaturalConclusion (r := r) d :=
  ⟨circle_all_scales_of_finite_windows d hc hr ht hfinite,
    natural_words_of_finite_windows d hc hr ht hfinite,
    unrestricted_natural_words_of_finite_windows d hc hr ht hfinite⟩

/-- The complete general conditional natural corollary under exactly the
paper's aggregated positive excess, for arbitrary positive original r,t. -/
theorem general_natural_corollary
    {c r t : ℕ} [NeZero c] (d : GeneralLocalData (c ^ t))
    (tags : ∀ P k : ℕ, PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hex : PaperAllScaleExcess (r := r) d tags) :
    GeneralNaturalConclusion (r := r) d := by
  apply generalNaturalConclusion_of_finite_windows d hc hr ht
  intro P k hP hk hS
  exact general_pure_all_scale_input c r t hc (by omega) (by omega) d P k hP hk hS
    (tags P k) (hex P k hP hk hS)

/-- The complete r=1 specialization under exactly the paper's all-scale
aggregated positive excess. The standard sieve input is already proved. -/
theorem natural_corollary_r_one {c t : ℕ} [NeZero c]
    (d : GeneralLocalData (c ^ t))
    (tags : ∀ P k : ℕ, PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c)
    (hc : 2 ≤ c) (ht : 1 ≤ t)
    (hex : PaperAllScaleExcess (r := 1) d tags) :
    GeneralNaturalConclusion (r := 1) d :=
  generalNaturalConclusion_of_finite_windows d hc (by decide) ht
    (all_finite_windows_rOne_of_paper d tags hc ht LambertDigits.Sieve.model_lemma26 hex)

#print axioms generalNaturalConclusion_of_finite_windows
#check @general_natural_corollary
#print axioms general_natural_corollary
#print axioms natural_corollary_r_one

end LambertDigits.Certificates

import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGoodClasses
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AJensenAverage

/-!
# A: actual AP patterns to an actual dyadic zero-word bound

The hypotheses are individual exact-pattern counts and individual Bernoulli
point atoms, together with the explicit arithmetic scales.  Good-class
density, the mean hit intensity, the capped Jensen step, and all moment
transfers are proved.  The displayed exceptional term is the literal global
arithmetic event, not a conditional/AP exception budget.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem a_dyadic_zero_word_from_raw (G e : ℕ → ℕ)
    (c t r L L₀ Δ Δsm cap J k q heightCap : ℕ) (cut ε rem atom C Csm H p : ℝ)
    (N Q T z : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hk : 0 < k)
    (hG : G 1 = c ^ r) (hJT : J ≤ T) (hTz : T ≤ z) (hcap : t * J ≤ cap)
    (hmodulus : SmallPrimeModulus T e Q)
    (hs : Summable (fun m : ℕ => (profileProduct G m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hε : 0 ≤ ε) (hrem : 0 ≤ rem) (hatom0 : 0 ≤ atom)
    (hC : 0 ≤ C) (hCsm : 0 < Csm) (hH : 0 ≤ H) (hp : 0 < p)
    (hheight : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallHeight G c T e a : ℝ)) ≤ H)
    (hmass : p ≤ 1 - ((H + r * Δsm) / t + 2) / Csm -
      (((range Q).filter (fun a => ¬aHeightGood G e c T J heightCap a)).card : ℝ) / Q)
    (hatom : ∀ s : ℕ, bernoulliAtom (middleWindow T z) s ≤ atom)
    (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ a ∈ range Q, ∀ s ≤ max (2 * k) q,
      (aAPData N Q a hQ hN J T z cap cut hJT).RawExactPatternEstimate s ε rem) :
    p * Real.exp (-(((t * (L + L₀) : ℕ) : ℝ) / t + 1 + (H + r * Δ) / t) / p) -
      Real.exp (-C) -
      aFiniteError (middleWindow T z) J c t L₀ k q cut ε rem
        (((t * (L + L₀) + heightCap + r * Δ : ℕ) : ℝ) * atom) C Csm - (Q : ℝ) / N -
      dyadicMean N (fun n => if aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n then 1 else 0) ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L
        (seriesValue (profileProduct G) (c ^ t)) n = 0 then 1 else 0) := by
  let Good := aPreGoodClasses G e c t r L L₀ Δsm J T z cap Q heightCap cut Csm
  let U := aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut
  let A : ℕ → Prop := fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L
    (seriesValue (profileProduct G) (c ^ t)) n = 0
  let Bad := aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut
  let moment : ℝ := ((t * (L + L₀) : ℕ) : ℝ) / t + 1 + (H + r * Δ) / t
  let err := aFiniteError (middleWindow T z) J c t L₀ k q cut ε rem
    (((t * (L + L₀) + heightCap + r * Δ : ℕ) : ℝ) * atom) C Csm
  have hNpos : 0 < N := by omega
  have hgood : Good ⊆ range Q := aPreGoodClasses_subset G e c t r L L₀ Δsm J T z cap Q heightCap cut Csm
  have hgoodmass : p ≤ (Good.card : ℝ) / Q := hmass.trans
    (aPreGoodClasses_mass_lower G e c t r L L₀ Δsm J T z cap Q heightCap cut Csm H
      hQ hc (by omega) hCsm hmodulus hheight)
  have hm : (1 / (Q : ℝ)) * (∑ a ∈ range Q, U a) ≤ moment :=
    mean_aProfileHitIntensity_le G e c t r L L₀ Δ J T z cap Q cut H hQ (by omega) hmodulus hheight
  have herr : 0 ≤ err := aFiniteError_nonneg _ _ _ _ _ _ _ _ hε hrem
    (by positivity) hC hCsm.le
  have hclass : ∀ a ∈ Good, U a ≤ C → Real.exp (-U a) - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0) := by
    intro a ha hU
    have ham := mem_filter.mp ha
    exact a_ap_zero_word_from_raw G e c t r L L₀ Δ Δsm cap J k q heightCap cut ε rem atom C Csm
      N Q a T z hQ hN hc ht hr hk hG hJT hTz hcap hmodulus hs hε hrem hatom0
      ham.2.2 (fun j hj s hs => hatom s) hU ham.2.1 hdegree (hraw a ham.1)
  exact dyadic_event_lower_jensen_capped hNpos hQ Good hgood U A Bad p moment err C hp
    (by dsimp only [moment]; positivity) herr
    (fun a ha => aProfileHitIntensity_nonneg G e c t r L L₀ Δ J T z cap cut a)
    hgoodmass hm hclass

end LambertDigits.Digits.Foundation.Resonant

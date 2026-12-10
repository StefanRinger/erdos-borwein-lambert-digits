import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGlobal
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGlobalExceptions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.EB4HeightWeights
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PositiveSeries

/-!
# Closing the finite A exceptional-set calculation

The global exception is eliminated in favor of the literal prime reciprocal
sum, the literal tilted prime sum, the elementary regularity count and the
actual far tail.  Both general profiles and the sharp EB4 height weights are
instantiated with concrete finite prime-power divisors.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem aGlobalBad_mass_general (G e : ℕ → ℕ) (c K t r L L₀ Δ Δsm T z : ℕ)
    {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (hc : 2 ≤ c) (ht : 0 < t) (hTz : T ≤ z)
    (hG : ∀ v, 2 ≤ v → G v ≤ c ^ (K * v))
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    dyadicMean N (fun n => if aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n then 1 else 0) ≤
      aRegularityError N J T e + aArithmeticExceptionError c t r L L₀ Δ Δsm T z N cut η (3 * K) +
        aFarBadMass G c t L N J := by
  exact aGlobalBad_mass_le (smallHeightWeightIndex T (3 * N + 3)) smallHeightWeightDivisor
    (smallHeightWeightCoefficient K) (fun i hi => smallHeightWeightCoefficient_nonneg K i)
    (fun i hi => smallHeightWeightDivisor_pos hi) G e c t r L L₀ Δ Δsm T z hN hJ hc ht hTz
    (fun p hp hpT i hi => smallHeightWeightDivisor_coprime hp hpT hi)
    (fun m hm => smallHeight_le_divisorWeight G c K T (3 * N) (by omega) hG hm)
    hη hcut (smallHeightWeightMass_le T (3 * N + 3) K)

theorem aGlobalBad_mass_eb4 (e : ℕ → ℕ) (L L₀ Δ Δsm T z : ℕ)
    {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (hTz : T ≤ z)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    dyadicMean N (fun n => if aGlobalBadEvent (fun v => v + 1) e 2 2 1 L L₀ Δ Δsm J T z cut n
      then 1 else 0) ≤
      aRegularityError N J T e + aArithmeticExceptionError 2 2 1 L L₀ Δ Δsm T z N cut η (3 / 2) +
        aFarBadMass (fun v => v + 1) 2 2 L N J := by
  exact aGlobalBad_mass_le (eb4HeightWeightIndex T (3 * N + 3)) eb4HeightWeightDivisor
    eb4HeightWeightCoefficient (fun i hi => eb4HeightWeightCoefficient_nonneg i)
    (fun i hi => eb4HeightWeightDivisor_pos hi) (fun v => v + 1) e 2 2 1 L L₀ Δ Δsm T z
    hN hJ (by norm_num) (by norm_num) hTz
    (fun p hp hpT i hi => eb4HeightWeightDivisor_coprime hp hpT hi)
    (fun m hm => eb4_smallHeight_le_divisorWeight T (3 * N) hm)
    hη hcut (eb4HeightWeightMass_le T (3 * N + 3))

theorem a_closed_eb4_dyadic_from_raw (e : ℕ → ℕ)
    (L L₀ Δ Δsm cap J k q heightCap : ℕ) (cut η ε rem atom C Csm p : ℝ)
    (N Q T z : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hk : 0 < k) (hJ : J ≤ N) (hJT : J ≤ T) (hTz : T ≤ z) (hcap : 2 * J ≤ cap)
    (hmodulus : SmallPrimeModulus T e Q)
    (hη : 0 ≤ η) (hcut : 0 < cut) (hε : 0 ≤ ε) (hrem : 0 ≤ rem) (hatom0 : 0 ≤ atom)
    (hC : 0 ≤ C) (hCsm : 0 < Csm) (hp : 0 < p)
    (hmass : p ≤ 1 - (((3 / 2 : ℝ) + Δsm) / 2 + 2) / Csm -
      (((range Q).filter (fun a => ¬aHeightGood (fun v => v + 1) e 2 T J heightCap a)).card : ℝ) / Q)
    (hatom : ∀ s : ℕ, bernoulliAtom (middleWindow T z) s ≤ atom)
    (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ a ∈ range Q, ∀ s ≤ max (2 * k) q,
      (aAPData N Q a hQ hN J T z cap cut hJT).RawExactPatternEstimate s ε rem) :
    p * Real.exp (-((L + L₀ : ℕ) + 1 + ((3 / 2 : ℝ) + Δ) / 2) / p) - Real.exp (-C) -
      aFiniteError (middleWindow T z) J 2 2 L₀ k q cut ε rem
        (((2 * (L + L₀) + heightCap + Δ : ℕ) : ℝ) * atom) C Csm - (Q : ℝ) / N -
      aRegularityError N J T e - aArithmeticExceptionError 2 2 1 L L₀ Δ Δsm T z N cut η (3 / 2) -
      aFarBadMass (fun v => v + 1) 2 2 L N J ≤
      dyadicMean N (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 4 L
        (seriesValue (profileProduct (fun v => v + 1)) 4) n = 0 then 1 else 0) := by
  have hg := a_dyadic_zero_word_from_raw (fun v => v + 1) e 2 2 1 L L₀ Δ Δsm cap J k q heightCap
    cut ε rem atom C Csm (3 / 2) p N Q T z hQ hN (by norm_num) (by norm_num) (by norm_num)
    hk (by norm_num) hJT hTz hcap hmodulus (summable_divisor_profile_terms (by norm_num))
    hε hrem hatom0 hC hCsm (by norm_num) hp (mean_cappedEB4Height_le hQ hmodulus)
    (by simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hmass) hatom hdegree hraw
  have hb := aGlobalBad_mass_eb4 e L L₀ Δ Δsm T z (by omega : 0 < N) hJ hTz hη hcut
  norm_num only [Nat.reducePow, Nat.one_mul, Nat.cast_mul, Nat.cast_ofNat, one_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hg
  linarith

end LambertDigits.Digits.Foundation.Resonant

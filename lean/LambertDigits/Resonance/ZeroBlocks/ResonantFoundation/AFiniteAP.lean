import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AErrorBudget
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AActualEvents
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AIntensityBindings
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AHitAtoms

/-!
# The finite A bound on literal arithmetic progressions

This instantiates the entire raw-pattern-to-word chain with the real prime
windows, the capped small profile, the actual coefficient product and the
literal exceptional event.  The only probabilistic analytic input is the
per-exact-pattern sieve estimate; local Bernoulli point-atom bounds remain
explicit and are converted to forbidden-window intensity bounds here.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def aProfileHitIntensity (G e : ℕ → ℕ)
    (c t r L L₀ Δ J T z cap : ℕ) (cut : ℝ) (a : ℕ) : ℝ :=
  aResidueHitIntensity (middleWindow T z) (Ioc 0 J) cap cut t r (t * (L + L₀)) Δ
    (cappedSmallRemainder G T e) (cappedSmallExponent r T e) (cappedSmallHeight G c T e) a

noncomputable def aProfileSmallIntensity (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap : ℕ) (cut : ℝ) (a : ℕ) : ℝ :=
  aResidueSmallIntensity (middleWindow T z) (Ioc 0 J) cap cut c t r (t * (L + L₀)) Δsm
    (cappedSmallRemainder G T e) (cappedSmallExponent r T e) (cappedSmallHeight G c T e) a

theorem aAPData_event_mean (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J T z cap : ℕ) (cut : ℝ) (hJT : J ≤ T) (A : ℕ → Prop) [DecidablePred A] :
    let D := aAPData N Q a hQ hN J T z cap cut hJT
    (∑ n ∈ D.sample.filter A, D.weight n) =
      apMean N Q a (fun n => if A n then 1 else 0) := by
  dsimp only [aAPData, apSieveData]
  simp only [apMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one_div]

theorem aProfileHitIntensity_nonneg (G e : ℕ → ℕ)
    (c t r L L₀ Δ J T z cap : ℕ) (cut : ℝ) (a : ℕ) :
    0 ≤ aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut a :=
  aResidueHitIntensity_nonneg _ _ _ _ _ _ _ _ _ _ _ _
    (fun _p hp => (middleWindow_prime hp).one_lt.le)

theorem aProfileSmallIntensity_nonneg (G e : ℕ → ℕ)
    (c t r L L₀ Δsm J T z cap : ℕ) (cut : ℝ) (a : ℕ) (hc : 1 ≤ c) :
    0 ≤ aProfileSmallIntensity G e c t r L L₀ Δsm J T z cap cut a := by
  apply aResidueSmallIntensity_nonneg
  · exact_mod_cast hc
  · exact fun p hp => (middleWindow_prime hp).one_lt.le

theorem a_ap_zero_word_from_raw (G e : ℕ → ℕ)
    (c t r L L₀ Δ Δsm cap J k q heightCap : ℕ) (cut ε rem atom C Csm : ℝ)
    (N Q a T z : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hk : 0 < k)
    (hG : G 1 = c ^ r) (hJT : J ≤ T) (hTz : T ≤ z) (hcap : t * J ≤ cap)
    (hmodulus : SmallPrimeModulus T e Q)
    (hs : Summable (fun m : ℕ => (profileProduct G m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hε : 0 ≤ ε) (hrem : 0 ≤ rem) (hatom0 : 0 ≤ atom)
    (hheight : ∀ j ∈ Ioc 0 J, aSmallHeight G e c T a j ≤ heightCap)
    (hatom : ∀ j ∈ Ioc 0 J, ∀ s ∈ aHitRanks cap t (aSmallExponent e r T a j) r j
      (t * (L + L₀)) (aSmallHeight G e c T a j) Δ,
        bernoulliAtom (middleWindow T z) s ≤ atom)
    (hHitCap : aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut a ≤ C)
    (hSmallCap : aProfileSmallIntensity G e c t r L L₀ Δsm J T z cap cut a ≤ Csm)
    (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ s ≤ max (2 * k) q,
      (aAPData N Q a hQ hN J T z cap cut hJT).RawExactPatternEstimate s ε rem) :
    Real.exp (-aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut a) -
      aFiniteError (middleWindow T z) J c t L₀ k q cut ε rem
        (((t * (L + L₀) + heightCap + r * Δ : ℕ) : ℝ) * atom) C Csm -
      apMean N Q a (fun n => if aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n then 1 else 0) ≤
      apMean N Q a (fun n => if LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L
        (seriesValue (profileProduct G) (c ^ t)) n = 0 then 1 else 0) := by
  let D := aAPData N Q a hQ hN J T z cap cut hJT
  let u := aSmallRemainder G e T a
  let E := aSmallExponent e r T a
  let h := aSmallHeight G e c T a
  let F := fun n j => (farFactors (n + j) z).card
  let d := fun n j => middleFactors (n + j) T z
  let m : ℝ := ((t * (L + L₀) + heightCap + r * Δ : ℕ) : ℝ) * atom
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hlocal : ∀ j ∈ D.shifts,
      (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).intensity j ≤ m := by
    intro j hj
    have hb := aHitFamily_intensity_le (middleWindow T z) cap cut atom t r
      (t * (L + L₀)) Δ u E h j (by omega)
      (fun p hp => (middleWindow_prime hp).one_lt.le) hatom0 (hatom j hj)
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ hatom0
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (hheight j hj) _) _
  have hp := D.a_word_mass_from_raw c t r L L₀ Δ Δsm cap J k q cut (profileProduct G)
    u E h F d (bRegular T e (Ioc 0 J)) ε rem m C Csm hc ht hr hcap rfl hk hs
    (fun j hj => aSmallRemainder_le_height G e (by omega) T a j)
    (aAPData_actual_core N Q a hQ hN J T z cap cut hJT e)
    (aAPData_profile G e c r hG N Q a hQ hN J T z cap cut hJT hmodulus hTz)
    hε hrem hm0 hlocal hHitCap hSmallCap hdegree hraw
  dsimp only at hp
  have hbad : D.sample.filter (aBufferBadEvent c t r L L₀ Δ Δsm J cut
      (profileProduct G) u E h F d (bRegular T e (Ioc 0 J))) =
      D.sample.filter (aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut) := by
    apply filter_congr
    intro n hn
    have hnAP : n ∈ apClass N Q a := hn
    have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
    exact a_class_bad_iff_global G e c t r L L₀ Δ Δsm J T z Q a n cut
      (by omega) hmodulus (mem_filter.mp hnAP).2
  rw [hbad] at hp
  rw [aAPData_event_mean N Q a hQ hN J T z cap cut hJT
    (aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut)] at hp
  have hwordMean := aAPData_event_mean N Q a hQ hN J T z cap cut hJT
    (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue (profileProduct G) (c ^ t)) n = 0)
  change (∑ n ∈ D.sample.filter (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L
    (seriesValue (profileProduct G) (c ^ t)) n = 0), D.weight n) = _ at hwordMean
  rw [hwordMean] at hp
  have he : ∀ s, (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).explicitMomentError
      ⌊cut⌋₊ ε rem m C s = aMomentError (middleWindow T z) J ⌊cut⌋₊ ε rem m C s := by
    intro s
    rw [ArithmeticSieveData.explicitMomentError_eq]
    change aMomentError (middleWindow T z) (Ioc 0 J).card _ _ _ _ _ _ = _
    simp only [Nat.card_Ioc, Nat.sub_zero]
  simp_rw [he] at hp
  have hcard : D.shifts.card = J := by
    change (Ioc 0 J).card = J
    simp only [Nat.card_Ioc, Nat.sub_zero]
  rw [hcard] at hp
  change Real.exp (-aProfileHitIntensity G e c t r L L₀ Δ J T z cap cut a) - _ - _ - _ - _ ≤ _ at hp
  unfold aFiniteError
  dsimp only [m] at hp
  linarith

end LambertDigits.Digits.Foundation.Resonant

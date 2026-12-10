import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AProbability

/-!
# A class bound derived from raw exact-pattern estimates

The zero-hit probability is obtained by Bonferroni and the actual weighted
small variable by the proved marked-tuple moment expansion.  No zero-hit,
weighted-moment or zero-word probability is an input.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

theorem a_small_markov_from_raw (D : ArithmeticSieveData)
    (cap : ℕ) (cut c : ℝ) (t r width Δ : ℕ) (u E h : ℕ → ℕ)
    (q : ℕ) (ε rem C : ℝ) {T : ℝ}
    (hc : 1 ≤ c) (hε : 0 ≤ ε) (hrem : 0 ≤ rem) (hT : 0 < T)
    (hcap : (D.aCoreData cap cut).weightedIntensity (aSmallMark c t r width Δ u E h) ≤ C)
    (hraw : ∀ s ≤ q, (D.aCoreData cap cut).RawExactPatternEstimate s ε rem) :
    (∑ n ∈ D.sample.filter (fun n => T ≤
      (D.aCoreData cap cut).weightedHitValue (aSmallMark c t r width Δ u E h) n), D.weight n) ≤
        ((1 + ε) * (C + q) ^ q + ((D.shifts.card : ℝ) * ⌊cut⌋₊) ^ q * rem) / T ^ q := by
  let S := D.aCoreData cap cut
  let β := aSmallMark c t r width Δ u E h
  have hβ : ∀ j ∈ S.shifts, ∀ d ∈ S.family j, 0 ≤ β j d ∧ β j d ≤ 1 := by
    intro j hj d hd
    exact aSmallMark_bounds hc _ _ _ _ _ _ _ _ _
  have hcard : ∀ j ∈ S.shifts, (S.family j).card ≤ ⌊cut⌋₊ := by
    intro j hj
    exact aCoreFamily_card_le D.primes cap cut D.prime_mem
  have hm := S.weighted_moment_from_raw_family_bound β q ⌊cut⌋₊ ε rem hβ hε hrem hraw hcard
  have hΛ0 : 0 ≤ S.weightedIntensity β := by
    exact sum_nonneg fun j hj => sum_nonneg fun d hd =>
      mul_nonneg (hβ j hj d hd).1 (S.coreWeight_nonneg d)
  have hp : (S.weightedIntensity β + q) ^ q ≤ (C + q) ^ q :=
    pow_le_pow_left₀ (by positivity) (add_le_add hcap le_rfl) q
  have hmain := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + ε by linarith)
  have hb := finite_markov_power S.sample S.weight (S.weightedHitValue β) q S.weight_nonneg
    (fun n hn => S.weightedHitValue_nonneg β (fun j hj d hd => (hβ j hj d hd).1) n) hT
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hT.le q)
  change (∑ n ∈ S.sample, S.weight n * S.weightedHitValue β n ^ q) ≤ _
  change (∑ n ∈ S.sample, S.weight n * S.weightedHitValue β n ^ q) ≤
    (1 + ε) * (S.weightedIntensity β + q) ^ q +
      ((D.shifts.card : ℝ) * ⌊cut⌋₊) ^ q * rem at hm
  linarith

theorem a_word_mass_from_raw (D : ArithmeticSieveData)
    (c t r L L₀ Δ Δsm cap J k q : ℕ) (cut : ℝ)
    (g u E h : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Finset ℕ)
    (regular : ℕ → Prop) (ε rem atom C Csm : ℝ)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hr : 1 ≤ r) (hcap : t * J ≤ cap)
    (hshifts : D.shifts = Ioc 0 J) (hk : 0 < k)
    (hs : Summable (fun m : ℕ => (g m : ℝ) / ((c ^ t : ℕ) : ℝ) ^ m))
    (hu : ∀ j ∈ Ioc 0 J, u j ≤ c ^ h j)
    (hcore : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J, D.core n j = some (d n j))
    (hcoeff : ∀ n ∈ D.sample, regular n → ∀ j ∈ Ioc 0 J,
      g (n + j) = u j * c ^ (E j + r * (d n j).card + r * F n j))
    (hε : 0 ≤ ε) (hrem : 0 ≤ rem) (hatom0 : 0 ≤ atom)
    (hatom : ∀ j ∈ D.shifts,
      (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).intensity j ≤ atom)
    (hHitCap : (D.aHitData cap cut t r (t * (L + L₀)) Δ u E h).totalIntensity ≤ C)
    (hSmallCap : (D.aCoreData cap cut).weightedIntensity
      (aSmallMark c t r (t * (L + L₀)) Δsm u E h) ≤ Csm)
    (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ s ≤ max (2 * k) q, (D.aCoreData cap cut).RawExactPatternEstimate s ε rem) :
    let H := D.aHitData cap cut t r (t * (L + L₀)) Δ u E h
    Real.exp (-H.totalIntensity) -
      2 * (Real.exp 1 * C / (2 * k : ℝ)) ^ (2 * k) -
      (∑ s ∈ range (2 * k), H.explicitMomentError ⌊cut⌋₊ ε rem atom C s) -
      ((1 + ε) * (Csm + q) ^ q + ((D.shifts.card : ℝ) * ⌊cut⌋₊) ^ q * rem) /
        ((c : ℝ) ^ (t * L₀) / 4) ^ q -
      (∑ n ∈ D.sample.filter (aBufferBadEvent c t r L L₀ Δ Δsm J cut g u E h F d regular),
        D.weight n) ≤
      ∑ n ∈ D.sample.filter (fun n =>
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt (c ^ t) L (seriesValue g (c ^ t)) n = 0), D.weight n := by
  dsimp only
  let H := D.aHitData cap cut t r (t * (L + L₀)) Δ u E h
  have hrawH : ∀ s ∈ range (2 * k), H.RawExactPatternEstimate s ε rem := by
    intro s hs
    exact D.aHitData_raw cap cut t r (t * (L + L₀)) Δ u E h s ε rem
      (hraw s ((Nat.le_of_lt (mem_range.mp hs)).trans (le_max_left _ _)))
  have hprod : ∀ j ∈ H.shifts, ∀ d ∈ H.family j, primeProduct d ≤ ⌊cut⌋₊ := by
    intro j hj d hd
    exact Nat.le_floor (mem_aCoreFamily.mp (mem_aHitFamily.mp hd).2.1).2.2
  have hh := H.no_hit_lower_explicit k ⌊cut⌋₊ hk (fun _ => ε) (fun _ => rem) atom C
    (fun _ _ => hε) (fun _ _ => hrem) hatom0 hatom hHitCap hdegree hprod hrawH
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  have hT : (0 : ℝ) < (c : ℝ) ^ (t * L₀) / 4 := by positivity
  have hw := D.a_small_markov_from_raw cap cut c t r (t * (L + L₀)) Δsm u E h
    q ε rem Csm hcR hε hrem hT hSmallCap
    (fun s hs => hraw s (hs.trans (le_max_right _ _)))
  have hp := D.zero_word_mass_lower c t r L L₀ Δ Δsm cap J cut g u E h F d regular
    hc ht hr hcap hshifts hs hu hcore hcoeff
  change Real.exp (-H.totalIntensity) - 2 * (Real.exp 1 * C / (2 * k : ℝ)) ^ (2 * k) -
    (∑ s ∈ range (2 * k), H.explicitMomentError ⌊cut⌋₊ ε rem atom C s) ≤
      ∑ n ∈ D.sample.filter (fun n => H.hitNumber n = 0), D.weight n at hh
  linarith

end LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

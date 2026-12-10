import LambertDigits.Pairs.FixedGap.MarkCuts
import LambertDigits.Pairs.FixedGap.PeriodicWeights
import LambertDigits.Pairs.FixedGap.RelativeMismatch

/-! # Exact and relative counting errors of the common mark cut -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary LambertDigits.Resonance.ZeroBlocks

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), removing the common
mark cut retains the exact exponent equation in both error counts. -/
theorem exactCappedMarkMassError {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (y k : ℕ) {u : ℝ} (hu : 0 < u)
    (hS : ∀ p ∈ d.S₀, p ≤ y) :
    |dyadicEventMass (exactEvent d b m S) u -
      periodicEqualityMass d b m (cappedMarkEvent d b S y k) u| ≤
      markMismatchMass d b m y k 0 u + markMismatchMass d b m y k b u := by
  let A := Ioc ⌊u⌋₊ ⌊2*u⌋₊
  let bad := fun n => (markMismatch y k n ∨ markMismatch y k (n+b)) ∧ exponentDifference d b n = m
  have hcard := abs_filter_card_sub_le A (exactEvent d b m S)
    (fun n => cappedMarkEvent d b S y k n ∧ exponentDifference d b n = m) bad (by
      intro n hn hgood
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
      by_cases he : exponentDifference d b n = m
      · have hz : ¬markMismatch y k n := fun h => hgood ⟨Or.inl h, he⟩
        have hs : ¬markMismatch y k (n+b) := fun h => hgood ⟨Or.inr h, he⟩
        simpa only [exactEvent, he, and_true] using markEventEqCapped d b S y k hn0 hS hz hs
      · simp only [exactEvent, he, and_false])
  have hcover : (A.filter bad).card ≤
      (A.filter (fun n => markMismatch y k n ∧ exponentDifference d b n = m)).card +
      (A.filter (fun n => markMismatch y k (n+b) ∧ exponentDifference d b n = m)).card := by
    have he : A.filter bad =
        A.filter (fun n => markMismatch y k n ∧ exponentDifference d b n = m) ∪
        A.filter (fun n => markMismatch y k (n+b) ∧ exponentDifference d b n = m) := by
      ext n
      simp only [mem_filter, mem_union, bad]
      tauto
    rw [he]
    exact card_union_le _ _
  have hc : ((A.filter bad).card : ℝ) ≤
      ((A.filter (fun n => markMismatch y k n ∧ exponentDifference d b n = m)).card : ℝ) +
      ((A.filter (fun n => markMismatch y k (n+b) ∧ exponentDifference d b n = m)).card : ℝ) := by
    exact_mod_cast hcover
  have hh := div_le_div_of_nonneg_right (hcard.trans (by convert! hc using 1 <;> congr 2 <;> ext n <;> simp)) hu.le
  unfold periodicEqualityMass dyadicEventMass markMismatchMass
  rw [← sub_div, abs_div, abs_of_pos hu]
  simpa only [add_div, Nat.add_zero, A] using hh

/-- Paper: app:proof-single-gap (Appendix C.2), the joint fixed
mark mismatch has a genuine unweighted dyadic bound on the same source. -/
theorem jointMarkMismatchDyadicBound (b y k : ℕ) {u : ℝ} (hu : 0 < u)
    (hb : b ≤ ⌊2*u⌋₊) :
    dyadicEventMass (fun n => markMismatch y k n ∨ markMismatch y k (n+b)) u ≤
      6*markCutoffError y k := by
  let N := ⌊2*u⌋₊
  have hsub : ((Ioc ⌊u⌋₊ N).filter
      (fun n => markMismatch y k n ∨ markMismatch y k (n+b))) ⊆
      ((Ioc 0 N).filter (fun n => badType y k n ∨ badType y k (n+b))) := by
    intro n hn
    obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hnI).1; omega, (mem_Ioc.mp hnI).2⟩, ?_⟩
    simpa only [markMismatchIffBadType] using hbad
  have hunion : ((Ioc 0 N).filter (fun n => badType y k n ∨ badType y k (n+b))).card ≤
      ((Ioc 0 N).filter (badType y k)).card +
      ((Ioc 0 (N+b)).filter (badType y k)).card := by
    rw [filter_or]
    exact (card_union_le _ _).trans
      (Nat.add_le_add_left (shiftedBadTypeCountLe y k N b) _)
  have hc :
      (((Ioc ⌊u⌋₊ N).filter (fun n => markMismatch y k n ∨ markMismatch y k (n+b))).card : ℝ) ≤
      ((Ioc 0 N).filter (badType y k)).card +
        (((Ioc 0 (N+b)).filter (badType y k)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans hunion
  have hz := badType_prefix_count_le y k N
  have hs := badType_prefix_count_le y k (N+b)
  have hbR : (b : ℝ) ≤ N := by exact_mod_cast hb
  have hN : (N : ℝ) ≤ 2*u := Nat.floor_le (by positivity)
  rw [Nat.cast_add] at hs
  have hbound :
      (((Ioc ⌊u⌋₊ N).filter (fun n => markMismatch y k n ∨ markMismatch y k (n+b))).card : ℝ) ≤
        6*u*badTypeError y k := by
    nlinarith [badTypeError_nonneg y k,
      mul_le_mul_of_nonneg_right hbR (badTypeError_nonneg y k),
      mul_le_mul_of_nonneg_right hN (badTypeError_nonneg y k)]
  unfold dyadicEventMass
  rw [markCutoffErrorEqTypeError]
  apply (div_le_iff₀ hu).mpr
  calc
    _ ≤ 6*u*badTypeError y k := by
      convert! hbound using 1 <;> congr 2 <;> ext n <;> simp [N]
    _ = _ := by ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.exactCappedMarkMassError
#print axioms LambertDigits.Pairs.FixedGap.jointMarkMismatchDyadicBound

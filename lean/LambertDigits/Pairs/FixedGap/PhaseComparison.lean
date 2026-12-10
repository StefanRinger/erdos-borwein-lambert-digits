import LambertDigits.Pairs.FixedGap.MarkCounts
import LambertDigits.Pairs.FixedGap.LowArithmetic
import LambertDigits.Pairs.FixedGap.GoodEventRate

/-! # The recorded periodic phase and the actual natural phase -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Resonance.ZeroBlocks

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the recorded phase
and the actual marked phase agree on the same good event and fixed cuts. -/
theorem phaseRecordedMassError {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (y k : ℕ) {u : ℝ} (hu : 0 < u)
    (hS : ∀ p ∈ d.S₀, p ≤ y) (hSmall : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    |dyadicEventMass (phaseEvent d b m S) u -
      dyadicEventMass (fun n => cappedMarkEvent d b S y k n ∧ recordedPhase d u b m n) u| ≤
      dyadicEventMass (fun n => markMismatch y k n ∨ markMismatch y k (n+b)) u +
        ((badSource u 1 0 b).card : ℝ)/u := by
  let A := Ioc ⌊u⌋₊ ⌊2*u⌋₊
  let bad := fun n => (markMismatch y k n ∨ markMismatch y k (n+b)) ∨ ¬goodSource u b n
  have hcard := abs_filter_card_sub_le A (phaseEvent d b m S)
    (fun n => cappedMarkEvent d b S y k n ∧ recordedPhase d u b m n) bad (by
      intro n hn hbad
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
      have hgood : goodSource u b n := by by_contra h; exact hbad (Or.inr h)
      have hz : ¬markMismatch y k n := fun h => hbad (Or.inl (Or.inl h))
      have hs : ¬markMismatch y k (n+b) := fun h => hbad (Or.inl (Or.inr h))
      unfold phaseEvent
      rw [markEventEqCapped d b S y k hn0 hS hz hs,
        recordedPhaseOnGood d hu.le b m hn0.ne' hgood hSmall horder])
  have hsource : A.filter (fun n => ¬goodSource u b n) = badSource u 1 0 b := by
    unfold badSource
    ext n
    simp only [A, initialClass, sample, mem_filter, Nat.ModEq, Nat.mod_one, and_true]
  have hcover : (A.filter bad).card ≤
      (A.filter (fun n => markMismatch y k n ∨ markMismatch y k (n+b))).card +
        (badSource u 1 0 b).card := by
    unfold bad
    rw [filter_or, ← hsource]
    exact card_union_le _ _
  have hc : ((A.filter bad).card : ℝ) ≤
      ((A.filter (fun n => markMismatch y k n ∨ markMismatch y k (n+b))).card : ℝ) +
        ((badSource u 1 0 b).card : ℝ) := by exact_mod_cast hcover
  have hh := div_le_div_of_nonneg_right
    (hcard.trans (by convert! hc using 1 <;> congr 2 <;> ext n <;> simp)) hu.le
  unfold dyadicEventMass
  rw [← sub_div, abs_div, abs_of_pos hu]
  convert! hh using 1 <;> simp only [add_div, A] <;> congr 6 <;> ext n <;> simp

/-- Paper: app:proof-single-gap (Appendix C.2), the real natural
phase is recovered with the fixed mark error and the actual λ⁻⁵ good-event error. -/
theorem phaseRecordedComparisonEventually {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (y k : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ y) :
    ∀ᶠ u : ℝ in atTop,
      |dyadicEventMass (phaseEvent d b m S) u -
        dyadicEventMass (fun n => cappedMarkEvent d b S y k n ∧ recordedPhase d u b m n) u| ≤
          6*markCutoffError y k + 14/LambertDigits.Correlation.Interface.lam u ^ 5 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (b : ℝ),
    exceptionalPrimesEventuallySmall d, modelUpperAboveCutoffEventually,
    badSourceMassEventually b, lambdaTendstoAtTop.eventually_ge_atTop 1]
      with u hu hb hsmall horder hbad hlam
  have hbN : b ≤ ⌊2*u⌋₊ := Nat.le_floor (by linarith)
  have hpoly : (1 : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := by
    simpa only [pow_zero] using pow_le_pow_right₀ hlam (by decide : 0 ≤ 25)
  have hbad' : ((badSource u 1 0 b).card : ℝ)/u ≤ 14/LambertDigits.Correlation.Interface.lam u ^ 5 := by
    simpa only [Nat.cast_one, one_div, mul_one, mul_comm _ (u⁻¹), div_eq_mul_inv] using
      hbad 1 0 (by decide) (one_dvd _) (by simpa using hpoly)
  exact (phaseRecordedMassError d b m S y k hu hS hsmall horder).trans
    (add_le_add (jointMarkMismatchDyadicBound b y k hu hbN) hbad')

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.phaseRecordedComparisonEventually

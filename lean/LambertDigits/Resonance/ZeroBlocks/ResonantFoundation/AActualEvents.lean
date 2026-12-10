import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AProbability
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AArithmeticData

/-!
# Actual integer-profile exceptions and their AP identification

The global bad event depends only on the shifted integers.  The equality
with the capped residue-class event is proved outside regularity, and both
events already include the failure of that same regularity condition.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem aSmallBadSum_congr_profiles (c t r width Δ : ℕ) (cut : ℝ)
    (u E h u' E' h' F : ℕ → ℕ) (d : ℕ → Finset ℕ) (J : ℕ)
    (heq : ∀ j ∈ Ioc 0 J, u j = u' j ∧ E j = E' j ∧ h j = h' j) :
    aSmallBadSum c t r width Δ cut u E h F d J =
      aSmallBadSum c t r width Δ cut u' E' h' F d J := by
  unfold aSmallBadSum
  apply sum_congr rfl
  intro j hj
  rw [(heq j hj).1, (heq j hj).2.1, (heq j hj).2.2]

theorem aBufferBadEvent_congr_profiles (c t r L L₀ Δ Δsm J : ℕ) (cut : ℝ)
    (g u E h u' E' h' : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ → ℕ → Finset ℕ)
    (regular : ℕ → Prop) (n : ℕ)
    (heq : ∀ j ∈ Ioc 0 J, u j = u' j ∧ E j = E' j ∧ h j = h' j) :
    aBufferBadEvent c t r L L₀ Δ Δsm J cut g u E h F d regular n ↔
      aBufferBadEvent c t r L L₀ Δ Δsm J cut g u' E' h' F d regular n := by
  have hhit : (∃ j ∈ Ioc 0 J, u j ≠ 0 ∧
      trueHit (t * j) (E j) r (d n j).card (F n j) (t * (L + L₀)) (h j) ∧ Δ < F n j) ↔
    (∃ j ∈ Ioc 0 J, u' j ≠ 0 ∧
      trueHit (t * j) (E' j) r (d n j).card (F n j) (t * (L + L₀)) (h' j) ∧ Δ < F n j) := by
    apply exists_congr
    intro j
    by_cases hj : j ∈ Ioc 0 J
    · rw [(heq j hj).1, (heq j hj).2.1, (heq j hj).2.2]
    · simp [hj]
  have hcore : (∃ j ∈ Ioc 0 J, u j ≠ 0 ∧
      bufferedHit (t * j) (E j) r (d n j).card (t * (L + L₀)) (h j) Δ ∧
        cut < (primeProduct (d n j) : ℝ)) ↔
    (∃ j ∈ Ioc 0 J, u' j ≠ 0 ∧
      bufferedHit (t * j) (E' j) r (d n j).card (t * (L + L₀)) (h' j) Δ ∧
        cut < (primeProduct (d n j) : ℝ)) := by
    apply exists_congr
    intro j
    by_cases hj : j ∈ Ioc 0 J
    · rw [(heq j hj).1, (heq j hj).2.1, (heq j hj).2.2]
    · simp [hj]
  unfold aBufferBadEvent
  rw [hhit, hcore, aSmallBadSum_congr_profiles c t r (t * (L + L₀)) Δsm cut
    u E h u' E' h' (F n) (d n) J heq]

noncomputable def aGlobalBadEvent (G e : ℕ → ℕ)
    (c t r L L₀ Δ Δsm J T z : ℕ) (cut : ℝ) (n : ℕ) : Prop :=
  aBufferBadEvent c t r L L₀ Δ Δsm J cut (profileProduct G)
    (fun j => smallRemainder G (n + j) T)
    (fun j => smallExponent r (n + j) T)
    (fun j => smallHeight G c (n + j) T)
    (fun n j => (farFactors (n + j) z).card)
    (fun n j => middleFactors (n + j) T z) (bRegular T e (Ioc 0 J)) n

theorem a_class_bad_iff_global (G e : ℕ → ℕ) (c t r L L₀ Δ Δsm J T z Q a n : ℕ)
    (cut : ℝ) (hn : 0 < n) (hmodulus : SmallPrimeModulus T e Q) (hmod : Nat.ModEq Q n a) :
    aBufferBadEvent c t r L L₀ Δ Δsm J cut (profileProduct G)
      (aSmallRemainder G e T a) (aSmallExponent e r T a) (aSmallHeight G e c T a)
      (fun n j => (farFactors (n + j) z).card)
      (fun n j => middleFactors (n + j) T z) (bRegular T e (Ioc 0 J)) n ↔
        aGlobalBadEvent G e c t r L L₀ Δ Δsm J T z cut n := by
  by_cases hreg : bRegular T e (Ioc 0 J) n
  · apply aBufferBadEvent_congr_profiles
    intro j hj
    have hp := small_profile_const_on_progression G c r (by omega) hmodulus hmod (hreg j hj).2
    exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩
  · exact iff_of_true (Or.inl hreg) (Or.inl hreg)

end LambertDigits.Digits.Foundation.Resonant

import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-!
# Transporting gain between two actual couplings

The projection of a maximal coupling is not identified with another
maximal coupling. Both are compared through their common arithmetic
original. A bounded pivot counter loses at most its bound times the sum
of the two error masses.
-/

noncomputable section
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Pisot.Transfer

variable {Ω Ω' N X : Type*}

theorem summable_weighted_bounded_nat {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hs : Summable p) (f : Ω → ℕ) (K : ℕ) (hf : ∀ ω, f ω ≤ K) :
    Summable (fun ω => p ω * (f ω : ℝ)) := by
  apply (hs.mul_right (K : ℝ)).of_norm_bounded
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp ω) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf ω) (hp ω)

/-- A local change on an actual exceptional set costs its probability
multiplied by the literal integer bound. -/
theorem weighted_nat_expectation_change_on_event {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (f g : Ω → ℕ) (K : ℕ)
    (hf : ∀ ω, f ω ≤ K) (hg : ∀ ω, g ω ≤ K) (E : Set Ω)
    (heq : ∀ ω, ω ∉ E → f ω = g ω) :
    (∑' ω, p ω * (f ω : ℝ)) ≤ (∑' ω, p ω * (g ω : ℝ)) +
      (K : ℝ) * weightedEventMass p E := by
  have hsf := summable_weighted_bounded_nat hp hs f K hf
  have hsg := summable_weighted_bounded_nat hp hs g K hg
  have hse := (hs.indicator E).mul_left (K : ℝ)
  rw [weightedEventMass, ← tsum_mul_left, ← hsg.tsum_add hse]
  apply Summable.tsum_le_tsum _ hsf (hsg.add hse)
  intro ω
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    have hbound : (f ω : ℝ) ≤ K := by exact_mod_cast hf ω
    have hgn : 0 ≤ p ω * (g ω : ℝ) := mul_nonneg (hp ω) (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hbound (hp ω)]
  · rw [Set.indicator_of_notMem hω, mul_zero, add_zero, heq ω hω]

/-- Exact expectation transport of a bounded count through an observed
marginal. This is an ordinary summable-fiber identity. -/
theorem weighted_nat_expectation_pushforward {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p) (n : Ω → N)
    (f : N → ℕ) (K : ℕ) (hf : ∀ x, f x ≤ K) :
    (∑' ω, p ω * (f (n ω) : ℝ)) =
      ∑' x, weightedPushforward p n x * (f x : ℝ) := by
  have hfiber := hasSum_weightedPushforward
    (summable_weighted_bounded_nat hp hs (fun ω => f (n ω)) K (fun ω => hf (n ω))).hasSum n
  rw [← hfiber.tsum_eq]
  apply tsum_congr
  intro x
  unfold weightedPushforward weightedEventMass
  rw [← tsum_mul_right]
  apply tsum_congr
  intro ω
  by_cases h : n ω = x
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ite_true]
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ite_false, zero_mul]

/-- The bounded comparison between two differently constructed couplings.
Only their actual original marginal is identified. -/
theorem bounded_two_couplings_gain
    {p : Ω → ℝ} {r : Ω' → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hr : ∀ ω, 0 ≤ r ω)
    (hsp : Summable p) (hsr : Summable r)
    (n : Ω → N) (n' : Ω' → N) (z : Ω → X) (z' : Ω' → X) (truth : N → X)
    (hmarginal : weightedPushforward p n = weightedPushforward r n')
    (f : N → X → ℕ) (K : ℕ) (hf : ∀ t x, f t x ≤ K) :
    (∑' ω, p ω * (f (n ω) (z ω) : ℝ)) ≤
      (∑' ω, r ω * (f (n' ω) (z' ω) : ℝ)) + (K : ℝ) *
        (weightedEventMass p {ω | z ω ≠ truth (n ω)} +
          weightedEventMass r {ω | z' ω ≠ truth (n' ω)}) := by
  have hleft := weighted_nat_expectation_change_on_event hp hsp
    (fun ω => f (n ω) (z ω)) (fun ω => f (n ω) (truth (n ω))) K
    (fun ω => hf _ _) (fun ω => hf _ _) {ω | z ω ≠ truth (n ω)}
    (fun ω h => by simp only [Set.mem_setOf_eq, not_not] at h; rw [h])
  have hright := weighted_nat_expectation_change_on_event hr hsr
    (fun ω => f (n' ω) (truth (n' ω))) (fun ω => f (n' ω) (z' ω)) K
    (fun ω => hf _ _) (fun ω => hf _ _) {ω | z' ω ≠ truth (n' ω)}
    (fun ω h => by simp only [Set.mem_setOf_eq, not_not] at h; rw [h])
  have htrue : (∑' ω, p ω * (f (n ω) (truth (n ω)) : ℝ)) =
      ∑' ω, r ω * (f (n' ω) (truth (n' ω)) : ℝ) := by
    rw [weighted_nat_expectation_pushforward hp hsp n (fun t => f t (truth t)) K
      (fun t => hf _ _), weighted_nat_expectation_pushforward hr hsr n'
      (fun t => f t (truth t)) K (fun t => hf _ _), hmarginal]
  linarith

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.bounded_two_couplings_gain

import LambertDigits.Normality.Divergence.Exponential.APMoments

/-!
# Literal active outside windows and capped small-prime costs

The actual active outside count is bounded by the two omitted prime
windows. The capped valuation vector has its true, unbounded natural
residual under the original AP law. No finite residual alphabet is
assumed or substituted.
-/

namespace LambertDigits.Normality.Divergence.Exponential.APMoments

open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Normality.Divergence.Exponential.RecordEntropy
open scoped Classical
noncomputable section

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem outside_reciprocal_le_windows {a : ℕ} (d : MStarDataDiv a)
    (D X w : ℕ) (z : ℝ) :
    (∑ p ∈ (boundedActivePrimes d D X).filter
      (fun p => p ∉ activePrimeWindow d.P₀ w z ∧ p ≤ Nat.sqrt X), 1 / (p : ℝ)) ≤
      primeReciprocalSum D w + primeReciprocalSum ⌊z⌋₊ (Nat.sqrt X) := by
  let U := (boundedActivePrimes d D X).filter
    (fun p => p ∉ activePrimeWindow d.P₀ w z ∧ p ≤ Nat.sqrt X)
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ w) (fun p => 1 / (p : ℝ))
  have hlo : U.filter (fun p => p ≤ w) ⊆ middleWindow D w := by
    intro p hp
    obtain ⟨hpU, hpw⟩ := mem_filter.mp hp
    have hpB := (mem_filter.mp (mem_filter.mp hpU).1).1
    obtain ⟨hpprime, hDp, _⟩ := (mem_boundedLargePrimes D X p).mp hpB
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hDp, hpw⟩, hpprime⟩
  have hhi : U.filter (fun p => ¬p ≤ w) ⊆ middleWindow ⌊z⌋₊ (Nat.sqrt X) := by
    intro p hp
    obtain ⟨hpU, hpw⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpnot, hpX⟩ := mem_filter.mp hpU
    obtain ⟨hpB, hpactive⟩ := mem_filter.mp hpA
    obtain ⟨hpprime, hDp, hpBound⟩ := (mem_boundedLargePrimes D X p).mp hpB
    have hpz : ⌊z⌋₊ < p := by
      by_contra hz
      exact hpnot ((mem_activePrimeWindow d.P₀ w p z).mpr
        ⟨hpprime, hpactive, by omega, by omega⟩)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpz, hpX⟩, hpprime⟩
  calc
    _ = (∑ p ∈ U.filter (fun p => p ≤ w), 1 / (p : ℝ)) +
        (∑ p ∈ U.filter (fun p => ¬p ≤ w), 1 / (p : ℝ)) := hsplit.symm
    _ ≤ _ := add_le_add
      (sum_le_sum_of_subset_of_nonneg hlo (fun _ _ _ => by positivity))
      (sum_le_sum_of_subset_of_nonneg hhi (fun _ _ _ => by positivity))

def outsideMomentBound (D w : ℕ) (z : ℝ) (N Q X : ℕ) : ℝ :=
  primeReciprocalSum D w + primeReciprocalSum ⌊z⌋₊ (Nat.sqrt X) +
    4 * (Q : ℝ) * (Nat.sqrt X : ℝ) / N + 1

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem outsideMomentBound_pos (D w : ℕ) (z : ℝ) (N Q X : ℕ) :
    0 < outsideMomentBound D w z N Q X := by
  have h1 := primeReciprocalSum_nonneg D w
  have h2 := primeReciprocalSum_nonneg ⌊z⌋₊ (Nat.sqrt X)
  dsimp only [outsideMomentBound]
  positivity

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperOutside_expectation_le_windows {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset w : ℕ) (z : ℝ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D (activePrimeWindow d.P₀ w z) (n+offset)).outsideActiveCount : ℝ)) ≤
      outsideMomentBound D w z N Q X := by
  have h := ap_paperOutside_expectation_le d hQ hN hmodulus s offset
    (activePrimeWindow d.P₀ w z) hX
  have hwin := outside_reciprocal_le_windows d D X w z
  have hn := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show 0 ≤ 2 * (Nat.sqrt X : ℝ) by positivity)
  have herr : 2 * (Nat.sqrt X : ℝ) / (apClass N Q s).card ≤
      4 * (Q : ℝ) * (Nat.sqrt X : ℝ) / N := by
    convert hn using 1 <;> (first | ring | rfl)
  exact h.trans (add_le_add (add_le_add hwin herr) le_rfl)

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperOutside_entropy_le_windows {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset w : ℕ) (z : ℝ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (activePrimeWindow d.P₀ w z) (n+offset)).outsideActiveCount) ≤
      log (outsideMomentBound D w z N Q X + 1) + 1 :=
  (apSample N Q s hQ hN).H_nat_le_log_of_mean _ (outsideMomentBound_pos _ _ _ _ _ _)
    (ap_paperOutside_expectation_le_windows d hQ hN hmodulus s offset w z hX)

def smallResidualMomentBound (N Q X : ℕ) : ℝ := 1 + 4 * (Q : ℝ) * (Nat.log 2 X : ℝ) / N

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem smallResidualMomentBound_pos (N Q X : ℕ) : 0 < smallResidualMomentBound N Q X := by
  unfold smallResidualMomentBound
  positivity

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_cappedValuation_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s offset : ℕ)
    (p : ActualSmallPrimeIndex D) (hp : p ∈ actualCappedSmallPrimes D Q s offset)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (fun n => (n+offset).factorization p.val) ≤
      natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  let S := apSample N Q s hQ hN
  have hdet : S.H (fun n => (n+offset).factorization p.val) ≤
      S.H (fun n => actualSmallValuationResidual D Q offset n p) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    rw [actual_smallValuation_capped hQ hj p hp, actual_smallValuation_capped hQ hi p hp, he]
  apply hdet.trans
  apply S.H_nat_le_of_mean _ (smallResidualMomentBound_pos _ _ _)
  rw [apSample_expectation]
  exact actual_smallValuationResidual_mean_le_uniform hQ hN p hp hX

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_cappedValuation_vector_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s offset : ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      fun p : ↥(actualCappedSmallPrimes D Q s offset) => (n+offset).factorization p.val.val) ≤
      ((actualCappedSmallPrimes D Q s offset).card : ℝ) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  apply ((apSample N Q s hQ hN).H_fintype_pi_le_sum _).trans
  have h := sum_le_sum (s := univ) (fun p (_ : p ∈ (univ : Finset
      ↥(actualCappedSmallPrimes D Q s offset))) =>
    ap_cappedValuation_entropy_le hQ hN s offset p.val p.property hX)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe] using h

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem natMeanEntropyBound_nonneg {mu : ℝ} (hmu : 0 < mu) :
    0 ≤ natMeanEntropyBound mu := by
  rw [natMeanEntropyBound_eq hmu]
  exact add_nonneg (log_nonneg (by linarith))
    (mul_nonneg hmu.le (log_nonneg ((one_le_div hmu).mpr (by linarith))))

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem mean_ap_cappedValuation_vector_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (offset : ℕ)
    (hX : ∀ s ∈ range Q, ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H (fun n =>
      fun p : ↥(actualCappedSmallPrimes D Q s offset) => (n+offset).factorization p.val.val)) / Q ≤
      (((smallPrimeWindow D).card : ℝ) / D) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := range Q) (fun s hs =>
      ap_cappedValuation_vector_entropy_le (D := D) hQ hN s offset (hX s hs)))
    (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  rw [← sum_mul] at h
  have hmean := mul_le_mul_of_nonneg_right (mean_actualCappedSmallPrimes_le hQ hD hcut offset)
    (natMeanEntropyBound_nonneg (smallResidualMomentBound_pos N Q X))
  exact h.trans (by convert hmean using 1 <;> ring)

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperRepeated_entropy_le_three_div {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s offset : ℕ) (P : Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X)
    (hboundary : 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N ≤ 2 / D) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (n+offset)).repeatedLarge) ≤
      natMeanEntropyBound (3 / D) + (3 / D) * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply RecordEntropy.entropy_mstar_repeated_le_mean (apSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P (n+offset) hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P (n+offset) hS hx)
  · positivity
  · have h := ap_paperRepeated_expectation_le_uniform d hQ hN hD hmodulus s offset P hX
    exact h.trans ((add_le_add le_rfl hboundary).trans_eq (by ring))

#print axioms outside_reciprocal_le_windows
#print axioms ap_paperOutside_expectation_le_windows
#print axioms ap_paperOutside_entropy_le_windows
#print axioms ap_cappedValuation_entropy_le
#print axioms ap_cappedValuation_vector_entropy_le
#print axioms mean_ap_cappedValuation_vector_entropy_le
#print axioms ap_paperRepeated_entropy_le_three_div

end
end LambertDigits.Normality.Divergence.Exponential.APMoments

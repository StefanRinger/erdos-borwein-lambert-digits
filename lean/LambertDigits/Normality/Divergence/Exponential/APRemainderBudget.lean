import LambertDigits.Normality.Divergence.Exponential.APWindowMoments
import LambertDigits.Normality.Divergence.Exponential.CappedRecords
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticReadMask

/-!
# Finite entropy budget for the literal shared read remainder

Every record is exactly (V,Q,Ecap). The vector is restricted to the
actual divisor read mask. Large-record costs retain its exact mean
cardinality, while the rare cap cost is averaged over fixed ambient
offsets. Every first moment was proved from actual AP divisibility.
-/

namespace LambertDigits.Normality.Divergence.Exponential.APMoments

open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Normality.Divergence.Exponential.RecordEntropy
open scoped Classical
noncomputable section

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperEcap_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s offset : ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (paperEcap D Q s offset) ≤
      ((actualCappedSmallPrimes D Q s offset).card : ℝ) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have hdet : (apSample N Q s hQ hN).H (paperEcap D Q s offset) ≤
      (apSample N Q s hQ hN).H (fun n =>
        fun p : ↥(actualCappedSmallPrimes D Q s offset) => (n+offset).factorization p.val.val) := by
    apply Sample.H_le_of_determined
    intro i hi j hj he
    unfold paperEcap
    apply image_congr
    intro p hp
    exact congrArg (fun v : ℕ => (p.val, v)) (congrFun he ⟨p, hp⟩)
  exact hdet.trans (ap_cappedValuation_vector_entropy_le hQ hN s offset hX)

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem entropy_paperEcapRest_le_components {Ω : Type*} (S : Sample Ω)
    {D : ℕ} (R : Ω → PaperEcapRestRecord D) :
    S.H R ≤ S.H (fun i => (R i).outsideActiveCount) +
      S.H (fun i => (R i).repeatedLarge) + S.H (fun i => (R i).ecap) := by
  have hdet : S.H R ≤ S.H (fun i =>
      ((R i).outsideActiveCount, ((R i).repeatedLarge, (R i).ecap))) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    have ho := congrArg Prod.fst he
    have hr := congrArg (fun x : ℕ × (RepeatRecord × Finset (ℕ × ℕ)) => x.2.1) he
    have hv := congrArg (fun x : ℕ × (RepeatRecord × Finset (ℕ × ℕ)) => x.2.2) he
    cases hRi : R i
    cases hRj : R j
    simp only [hRi, hRj] at ho hr hv ⊢
    congr
  have hout := S.H_pair_le (fun i => (R i).outsideActiveCount)
    (fun i => ((R i).repeatedLarge, (R i).ecap))
  have hrest := S.H_pair_le (fun i => (R i).repeatedLarge) (fun i => (R i).ecap)
  linarith

def repeatedMomentBound (N Q D X : ℕ) : ℝ :=
  1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N

def largeRecordEntropyBudget {a : ℕ} (d : MStarDataDiv a)
    (N Q D X w : ℕ) (z : ℝ) : ℝ :=
  (log (outsideMomentBound D w z N Q X + 1) + 1) +
    (natMeanEntropyBound (repeatedMomentBound N Q D X) +
      repeatedMomentBound N Q D X * log (8 * d.majorantBase ^ 2 : ℕ))

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperEcapRest_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s offset w : ℕ) (z : ℝ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (paperEcapRestRecord d D (activePrimeWindow d.P₀ w z) Q s offset) ≤
      largeRecordEntropyBudget d N Q D X w z +
        ((actualCappedSmallPrimes D Q s offset).card : ℝ) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have ho := ap_paperOutside_entropy_le_windows d hQ hN hmodulus s offset w z hX
  have hr := ap_paperRepeated_entropy_le d hQ hN hD hmodulus hS s offset
    (activePrimeWindow d.P₀ w z) hX
  have hc := ap_paperEcap_entropy_le (D := D) hQ hN s offset hX
  exact (entropy_paperEcapRest_le_components (apSample N Q s hQ hN) _).trans
    (add_le_add (add_le_add ho hr) hc)

def paperReadRemainder {a : ℕ} (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (Q T s n : ℕ) : ↥(arithmeticReadMask D T s) → PaperEcapRestRecord D :=
  fun t => paperEcapRestRecord d D P Q s t.val n

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperReadRemainder_entropy_le {a N Q D X T : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s w : ℕ) (z : ℝ)
    (hX : ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (apSample N Q s hQ hN).H (paperReadRemainder d D (activePrimeWindow d.P₀ w z) Q T s) ≤
      ((arithmeticReadMask D T s).card : ℝ) * largeRecordEntropyBudget d N Q D X w z +
        (∑ t ∈ range (T+1), ((actualCappedSmallPrimes D Q s t).card : ℝ)) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  apply ((apSample N Q s hQ hN).H_fintype_pi_le_sum _).trans
  have hpoint := sum_le_sum (s := univ) (fun t (_ : t ∈
      (univ : Finset ↥(arithmeticReadMask D T s))) =>
    ap_paperEcapRest_entropy_le d hQ hN hD hmodulus hS s t.val w z
      (hX t.val (mem_filter.mp t.property).1))
  have hsum : (∑ t : ↥(arithmeticReadMask D T s),
      ((actualCappedSmallPrimes D Q s t.val).card : ℝ)) ≤
      ∑ t ∈ range (T+1), ((actualCappedSmallPrimes D Q s t).card : ℝ) := by
    rw [sum_coe_sort (arithmeticReadMask D T s)
      (fun t : ℕ => ((actualCappedSmallPrimes D Q s t).card : ℝ))]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hcost := mul_le_mul_of_nonneg_right hsum
    (natMeanEntropyBound_nonneg (smallResidualMomentBound_pos N Q X))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
    ← sum_mul] at hpoint
  exact hpoint.trans (add_le_add le_rfl hcost)

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem mean_ap_paperReadRemainder_entropy_le {a N Q D X T : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D/2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (w : ℕ) (z : ℝ)
    (hX : ∀ s ∈ range Q, ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H
      (paperReadRemainder d D (activePrimeWindow d.P₀ w z) Q T s)) / Q ≤
      ((T+1 : ℕ) : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z +
        (((T+1 : ℕ) : ℝ) * ((smallPrimeWindow D).card : ℝ) / D) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := range Q) (fun s hs =>
      ap_paperReadRemainder_entropy_le d hQ hN hD hmodulus hS s w z (hX s hs)))
    (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  simp only [sum_add_distrib, ← sum_mul, add_div] at h
  have hreadMean := mean_arithmeticReadMask_card (T := T) hread
  have hcapMean := mean_sum_actualCappedSmallPrimes_le hQ hD hcut (range (T+1))
  simp only [card_range] at hcapMean
  have hcap := mul_le_mul_of_nonneg_right hcapMean
    (natMeanEntropyBound_nonneg (smallResidualMomentBound_pos N Q X))
  have hlarge :
      (∑ s ∈ range Q, ((arithmeticReadMask D T s).card : ℝ)) *
          largeRecordEntropyBudget d N Q D X w z / Q =
        ((T+1 : ℕ) : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z := by
    calc
      _ = ((∑ s ∈ range Q, ((arithmeticReadMask D T s).card : ℝ)) / Q) *
          largeRecordEntropyBudget d N Q D X w z := by ring
      _ = _ := by rw [hreadMean]
  rw [hlarge] at h
  exact h.trans (add_le_add le_rfl (by convert hcap using 1 <;> ring))

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem mean_ap_packedPaperReadRemainder_entropy_le {a N Q D X T : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D/2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (w : ℕ) (z : ℝ)
    (hX : ∀ s ∈ range Q, ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H
      ((apSample N Q s hQ hN).packedRemainder
        (paperReadRemainder d D (activePrimeWindow d.P₀ w z) Q T s))) / Q ≤
      ((T+1 : ℕ) : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z +
        (((T+1 : ℕ) : ℝ) * ((smallPrimeWindow D).card : ℝ) / D) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  simp_rw [Sample.H_packedRemainder]
  exact mean_ap_paperReadRemainder_entropy_le d hQ hN hD hmodulus hS hread hcut w z hX

#print axioms ap_paperEcap_entropy_le
#print axioms ap_paperEcapRest_entropy_le
#print axioms ap_paperReadRemainder_entropy_le
#print axioms mean_ap_paperReadRemainder_entropy_le
#print axioms mean_ap_packedPaperReadRemainder_entropy_le

end
end LambertDigits.Normality.Divergence.Exponential.APMoments

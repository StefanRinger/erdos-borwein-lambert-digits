import LambertDigits.MultiValue.Model.Exponential.APWindowMoments
import LambertDigits.MultiValue.Model.Exponential.CappedRecords
import LambertDigits.Normality.Divergence.Exponential.APRemainderBudget

/-! # The finite entropy budget of the actual multivalue read remainder

the exact outside vector, optional class labels and
capped small-prime record are charged once at each actually read offset.
-/

namespace LambertDigits.MultiValue.Model.Exponential.APMoments
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence.Exponential.APMoments
  (outsideMomentBound smallResidualMomentBound smallResidualMomentBound_pos
   natMeanEntropyBound_nonneg ap_paperEcap_entropy_le)
open scoped Classical
noncomputable section
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- Literal AP remainder moment and entropy estimate.
-/
theorem entropy_paperEcapRest_le_components {Ω : Type*} (S : Sample Ω)
    {D : ℕ} (R : Ω → PaperEcapRestRecord rank D) :
    S.H R ≤ S.H (fun i => (R i).outsideClassCount) +
      S.H (fun i => (R i).repeatedLarge) + S.H (fun i => (R i).ecap) := by
  have hdet : S.H R ≤ S.H (fun i =>
      ((R i).outsideClassCount, ((R i).repeatedLarge, (R i).ecap))) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    have ho := congrArg Prod.fst he
    have hr := congrArg (fun x : (Fin rank → ℕ) × (RecordEntropy.RepeatRecord rank × Finset (ℕ × ℕ)) => x.2.1) he
    have hv := congrArg (fun x : (Fin rank → ℕ) × (RecordEntropy.RepeatRecord rank × Finset (ℕ × ℕ)) => x.2.2) he
    cases hRi : R i
    cases hRj : R j
    simp only [hRi, hRj] at ho hr hv ⊢
    congr
  have hout := S.H_pair_le (fun i => (R i).outsideClassCount)
    (fun i => ((R i).repeatedLarge, (R i).ecap))
  have hrest := S.H_pair_le (fun i => (R i).repeatedLarge) (fun i => (R i).ecap)
  have hout' : S.H (fun i =>
      ((R i).outsideClassCount, ((R i).repeatedLarge, (R i).ecap))) ≤
      S.H (fun i => (R i).outsideClassCount) +
        S.H (fun i => ((R i).repeatedLarge, (R i).ecap)) := by
    convert hout using 1
    congr 1
  have hbound := hout'.trans (add_le_add (le_refl (S.H (fun i => (R i).outsideClassCount))) hrest)
  exact hdet.trans (by simpa only [add_assoc] using hbound)

def repeatedMomentBound (N Q D X : ℕ) : ℝ :=
  1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N

def largeRecordEntropyBudget  (d : MultiValueData a)
    (N Q D X w : ℕ) (z : ℝ) : ℝ :=
  rank * (log (outsideMomentBound D w z N Q X + 1) + 1) +
    (natMeanEntropyBound (repeatedMomentBound N Q D X) +
      repeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ))

/-- Literal AP remainder moment and entropy estimate.
-/
theorem ap_paperEcapRest_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s offset w : ℕ) (z : ℝ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (paperEcapRestRecord d D (fun b => activePrimeWindow (d.P b) w z) Q s offset) ≤
      largeRecordEntropyBudget d N Q D X w z +
        ((actualCappedSmallPrimes D Q s offset).card : ℝ) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have ho := ap_paperOutside_entropy_le_windows d hQ hN hmodulus s offset w z hX
  have hr := ap_paperRepeated_entropy_le d hQ hN hD hmodulus hS s offset
    (fun b => activePrimeWindow (d.P b) w z) hX
  have hc := ap_paperEcap_entropy_le (D := D) hQ hN s offset hX
  exact (entropy_paperEcapRest_le_components (apSample N Q s hQ hN) _).trans
    (add_le_add (add_le_add ho hr) hc)

def paperReadRemainder  (d : MultiValueData a) (D : ℕ) (P : Fin rank → Finset ℕ)
    (Q T s n : ℕ) : ↥(arithmeticReadMask D T s) → PaperEcapRestRecord rank D :=
  fun t => paperEcapRestRecord d D P Q s t.val n

/-- Literal AP remainder moment and entropy estimate.
-/
theorem ap_paperReadRemainder_entropy_le {N Q D X T : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s w : ℕ) (z : ℝ)
    (hX : ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (apSample N Q s hQ hN).H (paperReadRemainder d D (fun b => activePrimeWindow (d.P b) w z) Q T s) ≤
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

/-- Literal AP remainder moment and entropy estimate.
-/
theorem mean_ap_paperReadRemainder_entropy_le {N Q D X T : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D/2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (w : ℕ) (z : ℝ)
    (hX : ∀ s ∈ range Q, ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H
      (paperReadRemainder d D (fun b => activePrimeWindow (d.P b) w z) Q T s)) / Q ≤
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

/-- Literal AP remainder moment and entropy estimate.
-/
theorem mean_ap_packedPaperReadRemainder_entropy_le {N Q D X T : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D/2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (w : ℕ) (z : ℝ)
    (hX : ∀ s ∈ range Q, ∀ t ∈ range (T+1), ∀ n ∈ apClass N Q s, n + t ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H
      ((apSample N Q s hQ hN).packedRemainder
        (paperReadRemainder d D (fun b => activePrimeWindow (d.P b) w z) Q T s))) / Q ≤
      ((T+1 : ℕ) : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z +
        (((T+1 : ℕ) : ℝ) * ((smallPrimeWindow D).card : ℝ) / D) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  simp_rw [Sample.H_packedRemainder]
  exact mean_ap_paperReadRemainder_entropy_le d hQ hN hD hmodulus hS hread hcut w z hX

#print axioms ap_paperEcapRest_entropy_le
#print axioms ap_paperReadRemainder_entropy_le
#print axioms mean_ap_paperReadRemainder_entropy_le
#print axioms mean_ap_packedPaperReadRemainder_entropy_le

end
end LambertDigits.MultiValue.Model.Exponential.APMoments

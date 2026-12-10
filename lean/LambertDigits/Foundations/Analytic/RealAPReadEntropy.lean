import LambertDigits.Foundations.Analytic.RealAPRecordEntropy
import LambertDigits.Normality.Divergence.Pisot.SignedField

/-! actual signed read masks and coordinate
entropies on the original real source. The sole remaining input to this
finite adapter is the uniform outside-count entropy supplied by F.2.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the large-coordinate budget in nats. -/
def realLargeRecordEntropyBudget {a : ℕ} (d : MStarDataDiv a)
    (N : ℝ) (Q D X : ℕ) (outsideH : ℝ) : ℝ :=
  outsideH + (natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
    realRepeatedMomentBound N Q D X * log (8 * d.majorantBase ^ 2 : ℕ))

/-- Paper: read:average, exact mean of the actual signed read mask.
-/
theorem realSignedReadMaskAverage {D Q : ℕ} (hQ : 0 < Q)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q) (T : Finset ℤ) :
    (∑ s : Fin Q, ((Pisot.signedReadMask D T s.val).card : ℝ)) / Q =
      (T.card : ℝ) * octaveDivisorDensity D Q := by
  rw [Fin.sum_univ_eq_sum_range (fun s => ((Pisot.signedReadMask D T s).card : ℝ))]
  exact Pisot.signed_read_mask_mean hQ hread T

/-- Paper: lem:Frest (Lemma F.3), the rare cap cost is averaged over the exact original fixed offsets. -/
theorem realSignedCapCountAverage {D Q : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p) (T : Finset ℤ) :
    (∑ s : Fin Q, ∑ t ∈ T,
      ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ)) / Q ≤
      (T.card : ℝ) * (smallPrimeWindow D).card / D := by
  rw [Fin.sum_univ_eq_sum_range (fun s => ∑ t ∈ T,
    ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ)),
    sum_comm, sum_div]
  have hc := sum_le_sum (s := T) (fun t _ =>
    mean_actualCappedSmallPrimes_le hQ hD hcut (signedRemainderRepresentative Q t))
  simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using hc

/-- Paper: lem:Frest (Lemma F.3), the displayed sum of coordinate entropies before averaging s. -/
theorem realSignedReadCoordinateEntropySum {a Q D X : ℕ} {N : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (T : Finset ℤ) (s : Fin Q)
    (hnt : ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : ∀ t ∈ T, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideActiveCount) ≤ outsideH) :
    (∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t)) ≤
      ((Pisot.signedReadMask D T s.val).card : ℝ) *
        realLargeRecordEntropyBudget d N Q D X outsideH +
      (∑ t ∈ T, ((actualCappedSmallPrimes D Q s.val
        (signedRemainderRepresentative Q t)).card : ℝ)) *
        natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
  have hpoint := sum_le_sum (s := Pisot.signedReadMask D T s.val)
    (fun t ht => realAPSignedRecordEntropy d P hQ hN hD hmodulus hS s t
      (hnt t (mem_filter.mp ht).1) (hX t (mem_filter.mp ht).1)
      outsideH (hOutside t (mem_filter.mp ht).1))
  have hsum : (∑ t ∈ Pisot.signedReadMask D T s.val,
      ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ)) ≤
      ∑ t ∈ T, ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  have hcost := mul_le_mul_of_nonneg_right hsum
    (natMeanEntropyBound_nonneg (realSmallResidualMomentBoundPos hN0 Q X))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hpoint
  apply hpoint.trans
  dsimp only [realLargeRecordEntropyBudget]
  nlinarith

/-- Paper: lem:Frest (Lemma F.3), the true joint remainder is bounded by the displayed coordinate sum. -/
theorem realSignedReadJointEntropyLeSum {a Q D : ℕ} {N : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (T : Finset ℤ) (s : Fin Q) :
    (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainderField d D P Q T s.val) ≤
      ∑ t ∈ Pisot.signedReadMask D T s.val,
        (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) := by
  let S := realAPSample N Q s hQ hN
  let M := Pisot.signedReadMask D T s.val
  let V : ℕ → ↥M → PaperEcapRestRecord D := fun n t =>
    Pisot.signedPaperRemainder d D P Q s.val t.val n
  have hdet : S.H (Pisot.signedPaperRemainderField d D P Q T s.val) ≤ S.H V := by
    apply S.H_le_of_determined
    intro i hi j hj he
    funext t
    by_cases ht : t.val ∈ M
    · have hh := congrFun he ⟨t.val, ht⟩
      have ht' : t.val ∈ Pisot.signedReadMask D T s.val := ht
      simpa only [V, Pisot.signedPaperRemainderField, if_pos ht'] using hh
    · have ht' : t.val ∉ Pisot.signedReadMask D T s.val := ht
      simp only [Pisot.signedPaperRemainderField, if_neg ht']
  apply hdet.trans
  have hpi := S.H_fintype_pi_le_sum V
  change S.H V ≤ ∑ t : ↥M, S.H (Pisot.signedPaperRemainder d D P Q s.val t.val) at hpi
  rw [sum_coe_sort M (fun t : ℤ => S.H (Pisot.signedPaperRemainder d D P Q s.val t))] at hpi
  exact hpi

/-- Paper: lem:Frest (Lemma F.3), exact finite real-source entropy budget with the genuine divisor density. -/
theorem realMeanSignedReadEntropyLe {a Q D X : ℕ} {N : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p) (T : Finset ℤ)
    (hnt : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : ∀ s : Fin Q, ∀ t ∈ T, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideActiveCount) ≤ outsideH) :
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t)) / Q ≤
      (T.card : ℝ) * (octaveDivisorDensity D Q * realLargeRecordEntropyBudget d N Q D X outsideH +
        (((smallPrimeWindow D).card : ℝ) / D) * natMeanEntropyBound (realSmallResidualMomentBound N Q X)) := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) (fun s _ => realSignedReadCoordinateEntropySum d P
      hQ hN hD hmodulus hS T s (hnt s) (hX s) outsideH (hOutside s)))
    (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  simp only [sum_add_distrib, ← sum_mul, add_div] at h
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  have hcap := mul_le_mul_of_nonneg_right (realSignedCapCountAverage hQ hD hcut T)
    (natMeanEntropyBound_nonneg (realSmallResidualMomentBoundPos hN0 Q X))
  have hlarge : (∑ s : Fin Q, ((Pisot.signedReadMask D T s.val).card : ℝ)) *
      realLargeRecordEntropyBudget d N Q D X outsideH / Q =
      (T.card : ℝ) * octaveDivisorDensity D Q * realLargeRecordEntropyBudget d N Q D X outsideH := by
    calc
      _ = ((∑ s : Fin Q, ((Pisot.signedReadMask D T s.val).card : ℝ)) / Q) *
        realLargeRecordEntropyBudget d N Q D X outsideH := by ring
      _ = _ := by rw [realSignedReadMaskAverage hQ hread]
  rw [hlarge] at h
  have hcap' : (∑ s : Fin Q, ∑ t ∈ T,
      ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ)) *
        natMeanEntropyBound (realSmallResidualMomentBound N Q X) / Q ≤
      ((T.card : ℝ) * (smallPrimeWindow D).card / D) *
        natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
    convert hcap using 1 <;> ring
  exact (h.trans (add_le_add le_rfl hcap')).trans_eq (by ring)

end LambertDigits.Foundations.Analytic

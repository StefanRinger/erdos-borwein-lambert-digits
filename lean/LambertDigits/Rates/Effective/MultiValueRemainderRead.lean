import LambertDigits.Rates.Effective.MultiValueRemainderRecords
import LambertDigits.Foundations.Analytic.RealAPReadEntropy

/-! # Exact signed read-mask entropy for the multi-value record -/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments (natMeanEntropyBound_nonneg)
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective.MultiValueReal

/-- `lem:Frest` (the corresponding statement), the large-coordinate budget in nats.
-/
def realLargeRecordEntropyBudget {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (N : ℝ) (Q D X : ℕ) (outsideH : ℝ) : ℝ :=
  (rank : ℝ) * outsideH + (natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
    realRepeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ))

/-- `lem:Frest` (the corresponding statement), the displayed sum of coordinate entropies before averaging s.
-/
theorem realSignedReadCoordinateEntropySum {rank Q D X : ℕ} {a : Fin rank → ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (T : Finset ℤ) (s : Fin Q)
    (hnt : ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : ∀ t ∈ T, ∀ b : Fin rank, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤ outsideH) :
    (∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t)) ≤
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

/-- `lem:Frest` (the corresponding statement), the true joint remainder is bounded by the displayed coordinate sum.
-/
theorem realSignedReadJointEntropyLeSum {rank Q D : ℕ} {a : Fin rank → ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (T : Finset ℤ) (s : Fin Q) :
    (realAPSample N Q s hQ hN).H (signedPaperRemainderField d D P Q T s.val) ≤
      ∑ t ∈ Pisot.signedReadMask D T s.val,
        (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) := by
  let S := realAPSample N Q s hQ hN
  let M := Pisot.signedReadMask D T s.val
  let V : ℕ → ↥M → PaperEcapRestRecord rank D := fun n t =>
    signedPaperRemainder d D P Q s.val t.val n
  have hdet : S.H (signedPaperRemainderField d D P Q T s.val) ≤ S.H V := by
    apply S.H_le_of_determined
    intro i hi j hj he
    funext t
    by_cases ht : t.val ∈ M
    · have hh := congrFun he ⟨t.val, ht⟩
      have ht' : t.val ∈ Pisot.signedReadMask D T s.val := ht
      simpa only [V, signedPaperRemainderField, if_pos ht'] using hh
    · have ht' : t.val ∉ Pisot.signedReadMask D T s.val := ht
      simp only [signedPaperRemainderField, if_neg ht']
  apply hdet.trans
  have hpi := S.H_fintype_pi_le_sum V
  change S.H V ≤ ∑ t : ↥M, S.H (signedPaperRemainder d D P Q s.val t.val) at hpi
  rw [sum_coe_sort M (fun t : ℤ => S.H (signedPaperRemainder d D P Q s.val t))] at hpi
  exact hpi

/-- `lem:Frest` (the corresponding statement), exact finite real-source entropy budget with the genuine divisor density.
-/
theorem realMeanSignedReadEntropyLe {rank Q D X : ℕ} {a : Fin rank → ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p) (T : Finset ℤ)
    (hnt : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ s : Fin Q, ∀ t ∈ T, ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : ∀ s : Fin Q, ∀ t ∈ T, ∀ b : Fin rank, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤ outsideH) :
    (∑ s : Fin Q, ∑ t ∈ Pisot.signedReadMask D T s.val,
      (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t)) / Q ≤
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

#print axioms realSignedReadCoordinateEntropySum
#print axioms realSignedReadJointEntropyLeSum
#print axioms realMeanSignedReadEntropyLe

end LambertDigits.Rates.Effective.MultiValueReal

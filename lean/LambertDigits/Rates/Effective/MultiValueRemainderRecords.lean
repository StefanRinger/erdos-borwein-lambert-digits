import LambertDigits.MultiValue.Model.Exponential.APRemainderBudget
import LambertDigits.Foundations.Analytic.RealAPRecordEntropy
import LambertDigits.Normality.Divergence.Pisot.SignedField

/-! # The genuine multi-value remainder on real signed arithmetic sources -/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Foundations.Analytic
open LambertDigits.MultiValue.Model.Exponential LambertDigits.MultiValue.Model.Exponential.RecordEntropy
open LambertDigits.MultiValue.Model.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.APMoments (natMeanEntropyBound_nonneg)
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective.MultiValueReal

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- `lem:Frest`, the genuine multi-value
record at the original signed argument, with the exact small-prime codec.
-/
def signedPaperRemainder (d : LambertDigits.MultiValue.Model.MultiValueData a) (D : ℕ)
    (P : Fin rank → Finset ℕ) (Q s : ℕ) (t : ℤ) (n : ℕ) :
    PaperEcapRestRecord rank D :=
  paperEcapRestRecord d D P Q (s + signedRemainderRepresentative Q t) 0
    (signedArithmeticValue n t)

/-- `lem:Frest`, unread coordinates carry a
fixed zero record; all read coordinates retain their full actual payload.
-/
def signedPaperRemainderField (d : LambertDigits.MultiValue.Model.MultiValueData a) (D : ℕ)
    (P : Fin rank → Finset ℕ) (Q : ℕ) (T : Finset ℤ) (s n : ℕ)
    (t : ↥T) : PaperEcapRestRecord rank D :=
  if t.val ∈ LambertDigits.Normality.Divergence.Pisot.signedReadMask D T s then
    signedPaperRemainder d D P Q s t.val n
  else ⟨0, 0, ∅⟩

/-- `lem:Frest`, decoding the actual capped
signed record recovers the complete original arithmetic remainder.
-/
theorem signed_paper_remainder_expand {N : ℝ} {Q D n : ℕ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hQ : 0 < Q) (s : Fin Q) (hn : n ∈ probe N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    (signedPaperRemainder d D P Q s.val t n).expand Q
      (s.val + signedRemainderRepresentative Q t) 0 =
        paperRestRecord d D P (signedArithmeticValue n t) := by
  simpa only [signedPaperRemainder, Nat.add_zero] using
    paperEcapRestRecord_expand d (D := D) (t := 0) P hQ
      (realSignedArgumentInAuxiliaryAP hQ s hn t hnt)

/-- `lem:Frest`, class labels do not change
the exact repeated-prime excess or its real-source moment bound.
-/
theorem realAPRepeatedRecordMean {Q D X : ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s : Fin Q) (t : ℤ) (P : Fin rank → Finset ℕ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) ≤
        realRepeatedMomentBound N Q D X := by
  simpa only [repeatedExcess_eq_supportModel] using
    LambertDigits.Foundations.Analytic.realAPRepeatedRecordMean d.supportModel hQ hN hD hmodulus s t ∅ hnt hX

/-- `lem:Frest`, the actual class-labelled
repeated record has coding factor `4 (rank + 1) K^2` on the real source.
-/
theorem realAPRepeatedRecordEntropy {Q D X : ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : Fin Q) (t : ℤ) (P : Fin rank → Finset ℕ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge) ≤
      natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
        realRepeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_mstar_repeated_le_mean (realAPSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P _ hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P _ hS hx)
  · have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
    exact (realRepeatedMomentBoundPos hN0 hD Q X)
  · exact realAPRepeatedRecordMean d hQ hN hD hmodulus s t P hnt hX

/-- `lem:Frest`, the vector of all actual
outside counts costs at most the sum of its class entropies.
-/
theorem realAPOutsideVectorEntropy {Q D : ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (outsideH : ℝ)
    (hOutside : ∀ b : Fin rank, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤ outsideH) :
    (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount) ≤
      (rank : ℝ) * outsideH := by
  apply ((realAPSample N Q s hQ hN).H_fintype_pi_le_sum _).trans
  have h := sum_le_sum (s := univ) (fun b (_ : b ∈ (univ : Finset (Fin rank))) => hOutside b)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using h

/-- `lem:Frest`, the exact three-component
entropy estimate at an arbitrary original signed read.
-/
theorem realAPSignedRecordEntropy {Q D X : ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : ∀ b : Fin rank, (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideClassCount b) ≤ outsideH) :
    (realAPSample N Q s hQ hN).H (signedPaperRemainder d D P Q s.val t) ≤
      (rank : ℝ) * outsideH +
        (natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
          realRepeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ)) +
        ((actualCappedSmallPrimes D Q s.val
          (signedRemainderRepresentative Q t)).card : ℝ) *
          natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
  have hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t :=
    fun n hn => by have := hnt n hn; omega
  have hr := realAPRepeatedRecordEntropy d hQ hN hD hmodulus hS s t P hpos hX
  have hc := realAPEcapEntropy (D := D) hQ hN s t hnt hX
  have ho := realAPOutsideVectorEntropy d P hQ hN s t outsideH hOutside
  have hcomp := entropy_paperEcapRest_le_components (realAPSample N Q s hQ hN)
    (signedPaperRemainder d D P Q s.val t)
  apply hcomp.trans
  exact add_le_add (add_le_add ho hr) hc

#print axioms signed_paper_remainder_expand
#print axioms realAPRepeatedRecordMean
#print axioms realAPRepeatedRecordEntropy
#print axioms realAPOutsideVectorEntropy
#print axioms realAPSignedRecordEntropy

end LambertDigits.Rates.Effective.MultiValueReal

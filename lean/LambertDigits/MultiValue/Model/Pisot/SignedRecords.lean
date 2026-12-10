import LambertDigits.Normality.Divergence.Pisot.SignedRecords
import LambertDigits.MultiValue.Model.Exponential.APRemainderBudget

/-! Data-specific signed remainder adapters copied from the original
multiplicative arithmetic remainder module, with the local divergence datum. All finite
signed AP counting lemmas are reused directly. -/
noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.MultiValue.Model.Exponential LambertDigits.MultiValue.Model.Exponential.APMoments
open LambertDigits.MultiValue.Model.Exponential.RecordEntropy
open LambertDigits.Normality.Divergence.Exponential.APMoments
  (outsideMomentBound outsideMomentBound_pos smallResidualMomentBound
   smallResidualMomentBound_pos natMeanEntropyBound_nonneg)
open LambertDigits.Normality.Divergence.Pisot (ap_signed_ecap_entropy_le)
open scoped Classical BigOperators

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
def signedPaperRemainder (d : MultiValueData a) (D : ℕ) (P : Fin rank → Finset ℕ)
    (Q s : ℕ) (t : ℤ) (n : ℕ) : PaperEcapRestRecord rank D :=
  paperEcapRestRecord d D P Q (s + signedRemainderRepresentative Q t) 0
    (signedArithmeticValue n t)

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem signed_paper_remainder_expand {N Q D s n : ℕ} (d : MultiValueData a)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    (signedPaperRemainder d D P Q s t n).expand Q
        (s + signedRemainderRepresentative Q t) 0 =
      paperRestRecord d D P (signedArithmeticValue n t) := by
  simpa only [signedPaperRemainder, Nat.add_zero] using
    paperEcapRestRecord_expand d (D := D) (t := 0) P hQ
      (signed_arithmetic_value_ap_class_add hQ hn t hnt)

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem ap_signed_paper_excess_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s : ℕ) (t : ℤ) (P : Fin rank → Finset ℕ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) ≤
      repeatedMomentBound N Q D X := by
  simpa only [repeatedExcess_eq_supportModel, repeatedMomentBound,
    LambertDigits.Normality.Divergence.Exponential.APMoments.repeatedMomentBound] using
    LambertDigits.Normality.Divergence.Pisot.ap_signed_paper_excess_le d.supportModel
      hQ hN hD hmodulus s t ∅ hnt hX

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem ap_signed_paper_repeated_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : ℕ) (t : ℤ) (P : Fin rank → Finset ℕ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge) ≤
      natMeanEntropyBound (repeatedMomentBound N Q D X) +
        repeatedMomentBound N Q D X * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_mstar_repeated_le_mean (apSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P _ hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P _ hS hx)
  · unfold repeatedMomentBound
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    positivity
  · exact ap_signed_paper_excess_le d hQ hN hD hmodulus s t P hnt hX

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem ap_signed_paper_outside_count_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s w : ℕ) (z : ℝ) (t : ℤ) (b : Fin rank)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (signedArithmeticValue n t)).outsideClassCount b : ℝ)) ≤
      outsideMomentBound D w z N Q X := by
  apply le_trans _ (LambertDigits.Normality.Divergence.Pisot.ap_signed_paper_outside_count_le
    d.supportModel hQ hN hmodulus s w z t hnt hX)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ ((apSample N Q s hQ hN).w_nonneg n hn)
  dsimp only [LambertDigits.MultiValue.Model.Exponential.paperRestRecord, LambertDigits.Normality.Divergence.Exponential.paperRestRecord]
  exact_mod_cast card_le_card
    (outsideClass_subset_union d D w z b (signedArithmeticValue n t))

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem ap_signed_paper_outside_class_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s w : ℕ) (z : ℝ) (t : ℤ) (b : Fin rank)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (signedArithmeticValue n t)).outsideClassCount b) ≤
      log (outsideMomentBound D w z N Q X + 1) + 1 :=
  (apSample N Q s hQ hN).H_nat_le_log_of_mean _ (outsideMomentBound_pos _ _ _ _ _ _)
    (ap_signed_paper_outside_count_le d hQ hN hmodulus s w z t b hnt hX)

/-- the full outside-count vector costs the sum of its
marginal entropies; no independence is assumed for the arithmetic law.
-/
theorem ap_signed_paper_outside_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s w : ℕ) (z : ℝ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (signedArithmeticValue n t)).outsideClassCount) ≤
      rank * (log (outsideMomentBound D w z N Q X + 1) + 1) := by
  apply ((apSample N Q s hQ hN).H_fintype_pi_le_sum _).trans
  have h := sum_le_sum (s := univ) (fun b (_ : b ∈ (univ : Finset (Fin rank))) =>
    ap_signed_paper_outside_class_entropy_le d hQ hN hmodulus s w z t b hnt hX)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using h

/-- The genuine signed V/Q/Ecap remainder on the original arithmetic source.
-/
theorem ap_signed_paper_remainder_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s w : ℕ) (z : ℝ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H
        (signedPaperRemainder d D (fun b => activePrimeWindow (d.P b) w z) Q s t) ≤
      largeRecordEntropyBudget d N Q D X w z +
        ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have hpos : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t :=
    fun n hn => by have := hnt n hn; omega
  have ho := ap_signed_paper_outside_entropy_le d hQ hN hmodulus s w z t hpos hX
  have hr := ap_signed_paper_repeated_entropy_le d hQ hN hD hmodulus hS s t
    (fun b => activePrimeWindow (d.P b) w z) hpos hX
  have hc := ap_signed_ecap_entropy_le (D := D) hQ hN s t hnt hX
  have hh := (entropy_paperEcapRest_le_components (apSample N Q s hQ hN)
    (signedPaperRemainder d D (fun b => activePrimeWindow (d.P b) w z) Q s t)).trans
      (add_le_add (add_le_add ho hr) hc)
  simpa only [signedPaperRemainder, paperEcapRestRecord, Nat.add_zero,
    largeRecordEntropyBudget] using hh

#print axioms signed_paper_remainder_expand
#print axioms ap_signed_paper_remainder_entropy_le

end LambertDigits.MultiValue.Model.Pisot

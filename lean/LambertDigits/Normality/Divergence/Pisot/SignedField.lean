import LambertDigits.Normality.Divergence.Pisot.SignedRecords
import LambertDigits.Normality.Divergence.Exponential.FiniteRemainder
import LambertDigits.Foundations.Entropy.FrameworkData

/-! The literal signed V/Q/Ecap protocol. Only the needed reading-mask
definition is used from the active reading-field module; its additive budget
hull is not imported. -/
noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.APMoments
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false

/-- Paper: thm:J (Theorem 7.1), the common signed reading mask. -/
def signedReadMask (D : ℕ) (T : Finset ℤ) (s : ℕ) : Finset ℤ :=
  T.filter fun t => ∃ r ∈ LambertDigits.Foundations.Entropy.dilations D, (r : ℤ) ∣ (s : ℤ) + t

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
theorem signed_read_mask_event {D Q : ℕ} (hQ : 0 < Q)
    (hread : ∀ d ∈ Ioc (D / 2) D, d ∣ Q) (T : Finset ℤ) (s : ℕ) (t : ℤ) :
    t ∈ signedReadMask D T s ↔
      t ∈ T ∧ hasOctaveDivisor D (s + signedRemainderRepresentative Q t) := by
  have hdiv : ∀ d ∈ Ioc (D / 2) D,
      (d : ℤ) ∣ (s : ℤ) + t ↔ d ∣ s + signedRemainderRepresentative Q t := by
    intro d hd
    have hm := ((signed_remainder_representative_mod_eq hQ t).of_dvd
      (show (d : ℤ) ∣ (Q : ℤ) by exact_mod_cast hread d hd)).add_left (s : ℤ)
    rw [← Int.natCast_dvd_natCast, Nat.cast_add]
    exact hm.dvd_iff.symm
  change (t ∈ T.filter (fun t => ∃ d ∈ Ioc (D / 2) D, (d : ℤ) ∣ (s : ℤ) + t)) ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨ht, r, hr, hh⟩
    exact ⟨ht, r, hr, (hdiv r hr).mp hh⟩
  · rintro ⟨ht, r, hr, hh⟩
    exact ⟨ht, r, hr, (hdiv r hr).mpr hh⟩

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
theorem signed_read_mask_mean {D Q : ℕ} (hQ : 0 < Q)
    (hread : ∀ d ∈ Ioc (D / 2) D, d ∣ Q) (T : Finset ℤ) :
    (∑ s ∈ range Q, ((signedReadMask D T s).card : ℝ)) / Q =
      (T.card : ℝ) * octaveDivisorDensity D Q := by
  have hc : ∀ s, ((signedReadMask D T s).card : ℝ) =
      ∑ t ∈ T, if hasOctaveDivisor D (s + signedRemainderRepresentative Q t) then (1 : ℝ) else 0 := by
    intro s
    have he : signedReadMask D T s =
        T.filter (fun t => hasOctaveDivisor D (s + signedRemainderRepresentative Q t)) := by
      ext t
      rw [signed_read_mask_event hQ hread T s t, Finset.mem_filter]
    rw [he, sum_boole]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [sum_octaveDivisor_shift hread]
  simp only [sum_const, nsmul_eq_mul, octaveDivisorDensity]
  ring

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
def signedPaperRemainderField {a : ℕ} (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (Q : ℕ) (T : Finset ℤ) (s n : ℕ) (t : ↥T) : Exponential.PaperEcapRestRecord D :=
  if t.val ∈ signedReadMask D T s then signedPaperRemainder d D P Q s t.val n
  else ⟨0, 0, ∅⟩

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
def signedPaperProtocol {a : ℕ} (d : MStarDataDiv a)
    (N Q D : ℕ) (P : Finset ℕ) (T : Finset ℤ) (s : ℕ) :
    FiniteProtocol ℕ (↥T → Exponential.PaperEcapRestRecord D) where
  domain := apClass N Q s
  observe := signedPaperRemainderField d D P Q T s
  fallback := fun _ => ⟨0, 0, ∅⟩

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
theorem signed_paper_remainder_field_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (T : Finset ℤ) (s w : ℕ) (z : ℝ)
    (hnt : ∀ t ∈ T, ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ t ∈ T, ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H
        (signedPaperRemainderField d D (activePrimeWindow d.P₀ w z) Q T s) ≤
      ((signedReadMask D T s).card : ℝ) * largeRecordEntropyBudget d N Q D X w z +
        (∑ t ∈ T, ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ)) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  let S := apSample N Q s hQ hN
  let M := signedReadMask D T s
  let V : ℕ → ↥M → Exponential.PaperEcapRestRecord D := fun n t =>
    signedPaperRemainder d D (activePrimeWindow d.P₀ w z) Q s t.val n
  have hdet : S.H (signedPaperRemainderField d D (activePrimeWindow d.P₀ w z) Q T s) ≤
      S.H V := by
    apply S.H_le_of_determined
    intro i hi j hj he
    funext t
    by_cases ht : t.val ∈ M
    · have hh := congrFun he ⟨t.val, ht⟩
      have ht' : t.val ∈ signedReadMask D T s := ht
      simpa only [V, signedPaperRemainderField, if_pos ht'] using hh
    · have ht' : t.val ∉ signedReadMask D T s := ht
      simp only [signedPaperRemainderField, if_neg ht']
  apply hdet.trans
  apply (S.H_fintype_pi_le_sum V).trans
  have hpoint := sum_le_sum (s := univ) (fun t (_ : t ∈ (univ : Finset ↥M)) =>
    ap_signed_paper_remainder_entropy_le d hQ hN hD hmodulus hS s w z t.val
      (hnt t.val (mem_filter.mp t.property).1) (hX t.val (mem_filter.mp t.property).1))
  have hsum : (∑ t : ↥M,
      ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t.val)).card : ℝ)) ≤
      ∑ t ∈ T, ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ) := by
    rw [sum_coe_sort M (fun t : ℤ =>
      ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ))]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hcost := mul_le_mul_of_nonneg_right hsum
    (natMeanEntropyBound_nonneg (smallResidualMomentBound_pos N Q X))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
    ← sum_mul] at hpoint
  exact hpoint.trans (add_le_add le_rfl hcost)

/-- Paper: thm:J (Theorem 7.1), exact finite signed remainder coding and its entropy on the original AP source. -/
theorem mean_signed_paper_remainder_field_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hread : ∀ r ∈ Ioc (D / 2) D, r ∣ Q)
    (hcut : ∀ p ∈ smallPrimeWindow D, D ≤ p ^ Q.factorization p)
    (T : Finset ℤ) (w : ℕ) (z : ℝ)
    (hnt : ∀ s ∈ range Q, ∀ t ∈ T, ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ s ∈ range Q, ∀ t ∈ T, ∀ n ∈ apClass N Q s,
      signedArithmeticValue n t ≤ X) :
    (∑ s ∈ range Q, (apSample N Q s hQ hN).H
      (signedPaperRemainderField d D (activePrimeWindow d.P₀ w z) Q T s)) / Q ≤
      (T.card : ℝ) * (octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z +
        (((smallPrimeWindow D).card : ℝ) / D) *
          natMeanEntropyBound (smallResidualMomentBound N Q X)) := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := range Q) (fun s hs => signed_paper_remainder_field_entropy_le d
      hQ hN hD hmodulus hS T s w z (hnt s hs) (hX s hs)))
    (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  simp only [sum_add_distrib, ← sum_mul, add_div] at h
  have hcapMean : (∑ s ∈ range Q, ∑ t ∈ T,
      ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ)) / Q ≤
      (T.card : ℝ) * ((smallPrimeWindow D).card : ℝ) / D := by
    rw [sum_comm, sum_div]
    have hc := sum_le_sum (s := T) (fun t _ =>
      mean_actualCappedSmallPrimes_le hQ hD hcut (signedRemainderRepresentative Q t))
    simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using hc
  have hcap := mul_le_mul_of_nonneg_right hcapMean
    (natMeanEntropyBound_nonneg (smallResidualMomentBound_pos N Q X))
  have hlarge : (∑ s ∈ range Q, ((signedReadMask D T s).card : ℝ)) *
      largeRecordEntropyBudget d N Q D X w z / Q =
      (T.card : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z := by
    calc
      _ = ((∑ s ∈ range Q, ((signedReadMask D T s).card : ℝ)) / Q) *
        largeRecordEntropyBudget d N Q D X w z := by ring
      _ = _ := by rw [signed_read_mask_mean hQ hread]
  rw [hlarge] at h
  have hcap' : (∑ s ∈ range Q, ∑ t ∈ T,
      ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ)) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) / Q ≤
      ((T.card : ℝ) * (smallPrimeWindow D).card / D) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) := by
    calc
      _ = ((∑ s ∈ range Q, ∑ t ∈ T,
          ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ)) / Q) *
            natMeanEntropyBound (smallResidualMomentBound N Q X) := by ring
      _ ≤ _ := hcap
  calc
    _ ≤ (T.card : ℝ) * octaveDivisorDensity D Q * largeRecordEntropyBudget d N Q D X w z +
        ((T.card : ℝ) * (smallPrimeWindow D).card / D) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := h.trans (add_le_add le_rfl hcap')
    _ = _ := by ring

#print axioms signed_read_mask_mean
#print axioms mean_signed_paper_remainder_field_entropy_le

end LambertDigits.Normality.Divergence.Pisot

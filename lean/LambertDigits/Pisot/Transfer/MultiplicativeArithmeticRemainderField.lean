import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticRemainder
import LambertDigits.Pisot.Transfer.ActiveReadField
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEncoding

/-!
# One literal signed V/Q/Ecap record for every shared read offset

The known mask is applied before coding. The finite code is exactly the
image of that record on the original AP, using the existing FiniteProtocol.
-/

noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Resonance.Geometry.Converse.APMoments
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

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

def signedPaperRemainderField {a : ℕ} (d : MStarData a) (D : ℕ) (P : Finset ℕ)
    (Q : ℕ) (T : Finset ℤ) (s n : ℕ) (t : ↥T) : PaperEcapRestRecord D :=
  if t.val ∈ signedReadMask D T s then signedPaperRemainder d D P Q s t.val n
  else ⟨0, 0, ∅⟩

def signedPaperProtocol {a : ℕ} (d : MStarData a)
    (N Q D : ℕ) (P : Finset ℕ) (T : Finset ℤ) (s : ℕ) :
    FiniteProtocol ℕ (↥T → PaperEcapRestRecord D) where
  domain := apClass N Q s
  observe := signedPaperRemainderField d D P Q T s
  fallback := fun _ => ⟨0, 0, ∅⟩

theorem signed_paper_remainder_field_entropy_le {a N Q D X : ℕ} (d : MStarData a)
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
  let V : ℕ → ↥M → PaperEcapRestRecord D := fun n t =>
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

theorem mean_signed_paper_remainder_field_entropy_le {a N Q D X : ℕ} (d : MStarData a)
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

end LambertDigits.Pisot.Transfer

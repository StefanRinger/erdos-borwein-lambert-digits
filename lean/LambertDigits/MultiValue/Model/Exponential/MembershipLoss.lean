import LambertDigits.MultiValue.Model.Exponential.MembershipArithmetic
import LambertDigits.MultiValue.Model.Exponential.PaperVariance

/-! # The finite AP loss of the actual vector membership test

a large square costs one repeated-prime bound,
and the deviations of all actual outside class counts cost the sum of
their proven centered second moments.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence.Exponential.APMoments (repeatedMomentBound)
open LambertDigits.Normality.Divergence.Exponential.PaperVariance (roundedCenter int_deviation_iff_real)
open scoped Classical Topology

namespace LambertDigits.MultiValue.Model.Exponential.PaperVariance

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- the true vector-membership failure is
bounded uniformly in the AP residue and the physical read offset.
-/
theorem ap_membership_bad_le {N Q D C : ℕ} (d : MultiValueData a)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s t L : ℕ) (hL : 0 < L)
    (hsize : ∀ n ∈ apClass N Q s, n + t < (C + 1)^4)
    (hX : ∀ n ∈ apClass N Q s, n + t ≤ 3 * N) :
    (apSample N Q s hQ hN).expectation (fun n =>
      if paperMembershipBad d D P (fun b => roundedCenter (outsideMean d b D P C))
        L (n + t) then 1 else 0) ≤
      repeatedMomentBound N Q D (3 * N) +
        ∑ b : Fin rank, (2 * outsideMean d b D P C +
          24 * (Q : ℝ) * (truncatedOutsidePrimes d b D P C).card^2 / N + 25) /
            (L : ℝ)^2 := by
  let S := apSample N Q s hQ hN
  let rep (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ D < p ∧ p^2 ∣ n + t
  let dev (b : Fin rank) (n : ℕ) : Prop := (L : ℝ) <
    |((paperOutsideClassPrimes d D P b (n + t)).card : ℝ) -
      (roundedCenter (outsideMean d b D P C) : ℝ)|
  have hbad (n : ℕ) :
      paperMembershipBad d D P (fun b => roundedCenter (outsideMean d b D P C))
        L (n + t) ↔ rep n ∨ ∃ b, dev b n := by
    dsimp [paperMembershipBad, rep, dev, paperRestRecord]
    simp only [int_deviation_iff_real]
  have hsum_nonneg (n : ℕ) : 0 ≤ ∑ b : Fin rank, if dev b n then (1 : ℝ) else 0 :=
    sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hpoint (n : ℕ) :
      (if paperMembershipBad d D P
        (fun b => roundedCenter (outsideMean d b D P C)) L (n + t) then (1 : ℝ) else 0) ≤
      (if rep n then 1 else 0) + ∑ b : Fin rank, if dev b n then (1 : ℝ) else 0 := by
    by_cases hrep : rep n
    · rw [if_pos ((hbad n).mpr (Or.inl hrep)), if_pos hrep]
      linarith [hsum_nonneg n]
    · rw [if_neg hrep, zero_add]
      by_cases hdev : ∃ b, dev b n
      · rw [if_pos ((hbad n).mpr (Or.inr hdev))]
        obtain ⟨b, hb⟩ := hdev
        have hs := single_le_sum (s := (univ : Finset (Fin rank)))
          (f := fun b => if dev b n then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_univ b)
        simpa only [if_pos hb] using hs
      · rw [if_neg (fun h => (hbad n).mp h |>.elim hrep hdev)]
        exact hsum_nonneg n
  have he := sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation _ at he
  have hadd : S.expectation (fun n => (if rep n then (1 : ℝ) else 0) +
      ∑ b : Fin rank, if dev b n then (1 : ℝ) else 0) =
      S.expectation (fun n => if rep n then 1 else 0) +
        ∑ b : Fin rank, S.expectation (fun n => if dev b n then 1 else 0) := by
    simp only [Sample.expectation, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]
  rw [hadd] at he
  apply he.trans
  apply add_le_add
  · exact LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_large_square_mass_le
      d.supportModel ∅ hQ hN hD hmod s t hX
  · apply sum_le_sum
    intro b _
    have ht := real_centered_tail_le S
      (fun n => ((paperOutsideClassPrimes d D P b (n + t)).card : ℝ))
      (roundedCenter (outsideMean d b D P C) : ℝ)
      (by exact_mod_cast hL : (0 : ℝ) < L)
    apply ht.trans
    exact div_le_div_of_nonneg_right
      (ap_actual_outside_centered_secondMoment_le d b P hQ hN hmod s t hsize)
      (sq_nonneg _)

end LambertDigits.MultiValue.Model.Exponential.PaperVariance

import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfileMean

/-!
# Good-class density from actual small-prime profile means

Two elementary Markov steps and an exact finite Fubini identity control
classes with too many untame shifts. The profile means used in the concrete
corollaries have already been derived from the prime-power modulus.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def badShiftCount (J : Finset ℕ) (small : ℕ → ℕ)
    (cut : ℝ) (a : ℕ) : ℕ :=
  (J.filter (fun j => cut < (small (a + j) : ℝ))).card

theorem sum_badShiftCount (Q : ℕ) (J : Finset ℕ) (small : ℕ → ℕ) (cut : ℝ) :
    (∑ a ∈ range Q, (badShiftCount J small cut a : ℝ)) =
      ∑ j ∈ J, (((range Q).filter (fun a => cut < (small (a + j) : ℝ))).card : ℝ) := by
  simp only [badShiftCount, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact sum_comm

theorem bad_class_mass_of_shift_means {Q : ℕ} (hQ : 0 < Q)
    (J : Finset ℕ) (small : ℕ → ℕ) {cut loss S : ℝ}
    (hcut : 0 < cut) (hloss : 0 < loss)
    (hmean : ∀ j ∈ J, (1 / (Q : ℝ)) * (∑ a ∈ range Q, (small (a + j) : ℝ)) ≤ S) :
    (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
      loss < (badShiftCount J small cut a : ℝ))).card : ℝ) ≤
        (J.card : ℝ) * S / (cut * loss) := by
  have hpoint : ∀ j ∈ J, (1 / (Q : ℝ)) *
      (((range Q).filter (fun a => cut < (small (a + j) : ℝ))).card : ℝ) ≤ S / cut := by
    intro j hj
    exact residue_bad_mass_le_mean hQ (fun a => (small (a + j) : ℝ))
      (fun a ha => Nat.cast_nonneg _) hcut (hmean j hj)
  have hsum : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (badShiftCount J small cut a : ℝ)) ≤
      (J.card : ℝ) * (S / cut) := by
    rw [sum_badShiftCount, mul_sum]
    calc
      _ ≤ ∑ _j ∈ J, S / cut := sum_le_sum hpoint
      _ = _ := by simp
  have h := residue_bad_mass_le_mean hQ (fun a => (badShiftCount J small cut a : ℝ))
    (fun a ha => Nat.cast_nonneg _) hloss hsum
  convert h using 1
  ring

theorem good_class_mass_of_shift_means {Q : ℕ} (hQ : 0 < Q)
    (J : Finset ℕ) (small : ℕ → ℕ) {cut loss S : ℝ}
    (hcut : 0 < cut) (hloss : 0 < loss)
    (hmean : ∀ j ∈ J, (1 / (Q : ℝ)) * (∑ a ∈ range Q, (small (a + j) : ℝ)) ≤ S) :
    1 - (J.card : ℝ) * S / (cut * loss) ≤
      (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
        (badShiftCount J small cut a : ℝ) ≤ loss)).card : ℝ) := by
  have hb := bad_class_mass_of_shift_means hQ J small hcut hloss hmean
  have hs := sum_filter_add_sum_filter_not (range Q)
    (fun a => loss < (badShiftCount J small cut a : ℝ)) (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_range, not_lt] at hs
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have htotal := congrArg (fun x : ℝ => (1 / (Q : ℝ)) * x) hs
  rw [mul_add, one_div_mul_cancel hQr] at htotal
  linarith

theorem good_cappedSmallTotal_classes {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q)
    (J : Finset ℕ) {cut loss : ℝ} (hcut : 0 < cut) (hloss : 0 < loss) :
    1 - (J.card : ℝ) * (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) / (cut * loss) ≤
      (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
        (badShiftCount J (cappedSmallTotalCount T e) cut a : ℝ) ≤ loss)).card : ℝ) := by
  exact good_class_mass_of_shift_means hQpos J (cappedSmallTotalCount T e) hcut hloss
    (fun j hj => mean_cappedSmallTotal_shift_le hQpos hQ j)

theorem good_cappedSmallDistinct_classes {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q)
    (J : Finset ℕ) {cut loss : ℝ} (hcut : 0 < cut) (hloss : 0 < loss) :
    1 - (J.card : ℝ) * (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) / (cut * loss) ≤
      (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
        (badShiftCount J (cappedSmallDistinctCount T e) cut a : ℝ) ≤ loss)).card : ℝ) := by
  exact good_class_mass_of_shift_means hQpos J (cappedSmallDistinctCount T e) hcut hloss
    (fun j hj => mean_cappedSmallDistinct_shift_le hQpos hQ j)

end LambertDigits.Digits.Foundation.Resonant

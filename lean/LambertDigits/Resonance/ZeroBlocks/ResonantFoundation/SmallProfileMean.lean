import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallAdditiveProfile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Cast.Field

/-!
# Actual residue averages of capped small-prime profiles

The prime-power modulus gives exact divisibility probabilities on a full
residue system. Translation by a shift preserves the average. In particular,
the bounds below are proved for the literal capped profiles, including the
residue zero, and are not hypotheses on an abstract good-class distribution.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem range_dvd_card_of_dvd {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q) :
    ((range Q).filter (fun a => d ∣ a)).card = Q / d := by
  have h := Nat.count_modEq_card Q hd 0
  rw [Nat.count_eq_card_filter_range] at h
  simpa only [Nat.modEq_zero_iff_dvd, Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdQ,
    lt_self_iff_false, ↓reduceIte, Nat.add_zero] using h

/-- A finite periodic block has the same sum after any natural shift. -/
theorem sum_periodic_block (Q : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + Q) = f n) (j : ℕ) :
    (∑ a ∈ range Q, f (a + j)) = ∑ a ∈ range Q, f a := by
  induction j with
  | zero => simp
  | succ j ih =>
      have h0 := sum_range_succ (fun a => f (a + j)) Q
      have h1 := sum_range_succ' (fun a => f (a + j)) Q
      have he : (fun a => f ((a + 1) + j)) = fun a => f (a + (j + 1)) := by
        funext a
        congr 1
        omega
      rw [he] at h1
      have hp : f (Q + j) = f j := by simpa only [Nat.add_comm] using hperiod j
      simp only [Nat.zero_add, hp] at h0 h1
      linarith

theorem cappedValuation_periodic {p e Q : ℕ} (hQ : p ^ e ∣ Q) (a : ℕ) :
    cappedValuation p e (a + Q) = cappedValuation p e a := by
  apply cappedValuation_eq_of_modEq hQ
  simp [Nat.ModEq]

theorem sum_cappedValuation {p e Q : ℕ} (hp : 0 < p) (hQ : p ^ e ∣ Q) :
    (∑ a ∈ range Q, (cappedValuation p e a : ℝ)) =
      ∑ k ∈ Icc 1 (e - 1), (Q : ℝ) / (p : ℝ) ^ k := by
  have hcard : ∀ a, (cappedValuation p e a : ℝ) =
      ∑ k ∈ Icc 1 (e - 1), if p ^ k ∣ a then (1 : ℝ) else 0 := by
    intro a
    simp only [cappedValuation, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [hcard]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hkQ : p ^ k ∣ Q :=
    (pow_dvd_pow p ((mem_Icc.mp hk).2.trans (Nat.sub_le e 1))).trans hQ
  have hkpos : 0 < p ^ k := pow_pos hp k
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, range_dvd_card_of_dvd hkpos hkQ]
  rw [Nat.cast_div hkQ (by exact_mod_cast hkpos.ne'), Nat.cast_pow]

theorem mean_cappedValuation_shift {p e Q : ℕ} (hp : 0 < p) (hQpos : 0 < Q)
    (hQ : p ^ e ∣ Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedValuation p e (a + j) : ℝ)) =
      ∑ k ∈ Icc 1 (e - 1), 1 / (p : ℝ) ^ k := by
  rw [sum_periodic_block Q (fun a => (cappedValuation p e a : ℝ))
    (fun a => congrArg Nat.cast (cappedValuation_periodic hQ a)) j]
  rw [sum_cappedValuation hp hQ, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
  field_simp

theorem capped_geometric_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (∑ k ∈ Icc 1 (e - 1), 1 / (p : ℝ) ^ k) ≤ 1 / ((p : ℝ) - 1) := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpr
  have hset : Icc 1 (e - 1) = Ico 1 e := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset]
  simp_rw [one_div, ← inv_pow]
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := e)
    (inv_nonneg.mpr hp0.le) hinv
  have heq : (p : ℝ)⁻¹ ^ 1 / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) - 1) := by
    field_simp
  simpa only [one_div] using hg.trans_eq heq

theorem mean_cappedValuation_shift_le {p e Q : ℕ} (hp : Nat.Prime p)
    (hQpos : 0 < Q) (hQ : p ^ e ∣ Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedValuation p e (a + j) : ℝ)) ≤
      1 / ((p : ℝ) - 1) := by
  rw [mean_cappedValuation_shift hp.pos hQpos hQ j]
  exact capped_geometric_le hp.two_le e

theorem cappedSmallDistinctCount_le_total (T : ℕ) (e : ℕ → ℕ) (a : ℕ) :
    cappedSmallDistinctCount T e a ≤ cappedSmallTotalCount T e a := by
  unfold cappedSmallDistinctCount cappedSmallTotalCount
  rw [card_filter]
  apply sum_le_sum
  intro p hp
  split <;> omega

theorem mean_cappedSmallTotal_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallTotalCount T e (a + j) : ℝ)) ≤
      ∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1) := by
  unfold cappedSmallTotalCount
  simp_rw [Nat.cast_sum]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun p hp => mean_cappedValuation_shift_le
    (mem_smallPrimeWindow.mp hp).1 hQpos (hQ p hp).2 j

theorem mean_cappedSmallDistinct_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, (cappedSmallDistinctCount T e (a + j) : ℝ)) ≤
      ∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1) := by
  apply le_trans _ (mean_cappedSmallTotal_shift_le hQpos hQ j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro a ha
  exact_mod_cast cappedSmallDistinctCount_le_total T e (a + j)

/-- Elementary Markov on the actual finite residue system. -/
theorem residue_bad_mass_le_mean {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ)
    (hf : ∀ a ∈ range Q, 0 ≤ f a) {cut S : ℝ} (hcut : 0 < cut)
    (hmean : (1 / (Q : ℝ)) * (∑ a ∈ range Q, f a) ≤ S) :
    (1 / (Q : ℝ)) * (((range Q).filter (fun a => cut < f a)).card : ℝ) ≤ S / cut := by
  have hsum : cut * (((range Q).filter (fun a => cut < f a)).card : ℝ) ≤
      ∑ a ∈ range Q, f a := by
    calc
      _ = ∑ _a ∈ (range Q).filter (fun a => cut < f a), cut := by simp; ring
      _ ≤ ∑ a ∈ (range Q).filter (fun a => cut < f a), f a :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a ha _ => hf a ha)
  have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Q : ℝ))
  apply (le_div_iff₀ hcut).mpr
  nlinarith

theorem bad_cappedSmallTotal_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ)
    {cut : ℝ} (hcut : 0 < cut) :
    (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
      cut < (cappedSmallTotalCount T e (a + j) : ℝ))).card : ℝ) ≤
      (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) / cut := by
  exact residue_bad_mass_le_mean hQpos (fun a => (cappedSmallTotalCount T e (a + j) : ℝ))
    (fun a ha => Nat.cast_nonneg _) hcut (mean_cappedSmallTotal_shift_le hQpos hQ j)

theorem bad_cappedSmallDistinct_shift_le {T Q : ℕ} {e : ℕ → ℕ}
    (hQpos : 0 < Q) (hQ : SmallPrimeModulus T e Q) (j : ℕ)
    {cut : ℝ} (hcut : 0 < cut) :
    (1 / (Q : ℝ)) * (((range Q).filter (fun a =>
      cut < (cappedSmallDistinctCount T e (a + j) : ℝ))).card : ℝ) ≤
      (∑ p ∈ smallPrimeWindow T, 1 / ((p : ℝ) - 1)) / cut := by
  exact residue_bad_mass_le_mean hQpos (fun a => (cappedSmallDistinctCount T e (a + j) : ℝ))
    (fun a ha => Nat.cast_nonneg _) hcut (mean_cappedSmallDistinct_shift_le hQpos hQ j)

end LambertDigits.Digits.Foundation.Resonant

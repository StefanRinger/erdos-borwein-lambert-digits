import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfileMean
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Positive divisor weights on actual initial intervals

The exact floor count, and not a density assertion, controls every term.
When a large-prime product is coprime to the small prime-power divisors,
the weighted count has no additive `+1` remainder.  These are the raw
arithmetic inputs for the global overflow and Rankin estimates.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def divisorWeight {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ I, if d i ∣ m then c i else 0

noncomputable def divisorWeightMass {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) : ℝ := ∑ i ∈ I, c i / (d i : ℝ)

theorem divisorWeight_nonneg {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i) (m : ℕ) :
    0 ≤ divisorWeight I d c m := by
  apply sum_nonneg
  intro i hi
  split_ifs
  · exact hc i hi
  · exact le_refl _

theorem divisorWeightMass_nonneg {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i) :
    0 ≤ divisorWeightMass I d c :=
  sum_nonneg fun i hi => div_nonneg (hc i hi) (Nat.cast_nonneg _)

theorem prefix_divisibility_count_le (X d : ℕ) :
    ((((Ioc 0 X).filter (fun m => d ∣ m)).card : ℕ) : ℝ) ≤ (X : ℝ) / d := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

theorem weighted_multiples_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    {X Q : ℕ} (hQ : 0 < Q) (hd : ∀ i ∈ I, 0 < d i)
    (hcop : ∀ i ∈ I, Nat.Coprime Q (d i)) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => Q ∣ m), (1 + divisorWeight I d c m)) ≤
      (X : ℝ) / Q * (1 + divisorWeightMass I d c) := by
  let S := (Ioc 0 X).filter (fun m => Q ∣ m)
  have hboth (i : ι) (hi : i ∈ I) :
      S.filter (fun m => d i ∣ m) =
        (Ioc 0 X).filter (fun m => Q * d i ∣ m) := by
    ext m
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hm, hQm⟩, hdm⟩
      exact ⟨hm, (hcop i hi).mul_dvd_of_dvd_of_dvd hQm hdm⟩
    · rintro ⟨hm, hprod⟩
      exact ⟨⟨hm, (Nat.dvd_mul_right Q (d i)).trans hprod⟩,
        (Nat.dvd_mul_left (d i) Q).trans hprod⟩
  have hsum : (∑ m ∈ S, divisorWeight I d c m) =
      ∑ i ∈ I, c i * (((S.filter (fun m => d i ∣ m)).card : ℕ) : ℝ) := by
    unfold divisorWeight
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hbound : (∑ m ∈ S, divisorWeight I d c m) ≤
      (X : ℝ) / Q * divisorWeightMass I d c := by
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ I, c i * ((X : ℝ) / (Q * d i : ℕ)) := by
        apply sum_le_sum
        intro i hi
        rw [hboth i hi]
        exact mul_le_mul_of_nonneg_left (prefix_divisibility_count_le X (Q * d i)) (hc i hi)
      _ = _ := by
        unfold divisorWeightMass
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        push_cast
        field_simp
  have hcount : (S.card : ℝ) ≤ (X : ℝ) / Q := prefix_divisibility_count_le X Q
  change (∑ m ∈ S, (1 + divisorWeight I d c m)) ≤ _
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  nlinarith

theorem weighted_multiples_fraction_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    {X Q : ℕ} (hX : 0 < X) (hQ : 0 < Q) (hd : ∀ i ∈ I, 0 < d i)
    (hcop : ∀ i ∈ I, Nat.Coprime Q (d i)) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => Q ∣ m), (1 + divisorWeight I d c m)) / X ≤
      (1 + divisorWeightMass I d c) / Q := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ((X : ℝ) / Q * (1 + divisorWeightMass I d c)) / X :=
      div_le_div_of_nonneg_right (weighted_multiples_le I d c hc hQ hd hcop) hXr.le
    _ = _ := by field_simp

end LambertDigits.Digits.Foundation.Resonant

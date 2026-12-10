import LambertDigits.Thin.Counting

/-! # Product counting for independent finite choices of m₀ and t -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem product_event_card_eq_sum {α : Type*} {β : Type*} (R : Finset α) (I : Finset β)
    (E : α → β → Prop) :
    ((R ×ˢ I).filter fun x => E x.1 x.2).card =
      ∑ m ∈ R, (I.filter (E m)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- Uniform product counting is exactly the iterated finite mean.
The convention 0/0 = 0 also handles empty sets correctly. -/
theorem product_event_proportion_eq_mean {α : Type*} {β : Type*} (R : Finset α) (I : Finset β)
    (E : α → β → Prop) :
    (((R ×ˢ I).filter fun x => E x.1 x.2).card : ℝ) / (R ×ˢ I).card =
      (∑ m ∈ R, ((I.filter (E m)).card : ℝ) / I.card) / R.card := by
  rw [product_event_card_eq_sum, Finset.card_product, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_div]
  ring

/-- The individual positive progression sample, with the literal
compatibility indicator and truncated endpoint error. -/
theorem positive_progression_proportion_le {a T X : ℕ} (ha : 0 < a) (hT : 0 < T)
    (M : ℕ) (n : ℤ)
    (hcoords : ∀ t ∈ Icc (1 : ℤ) (T : ℤ), 0 < n + t * M ∧ n + t * M ≤ (X : ℤ)) :
    ((((Icc (1 : ℤ) (T : ℤ)).filter fun t => (a : ℤ) ∣ n + t * M).card : ℝ) / T) ≤
      (if (Nat.gcd a M : ℤ) ∣ n then 1 else 0) * (Nat.gcd a M : ℝ) / a +
        (if a ≤ X then (1 : ℝ) / T else 0) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  by_cases hcut : a ≤ X
  · rw [if_pos hcut]
    have hI : Icc (1 : ℤ) (T : ℤ) = Ico 1 (1 + (T : ℤ)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hc := progression_dvd_count_le (M := M) ha n 1 T
    rw [← hI] at hc
    by_cases hm : (Nat.gcd a M : ℤ) ∣ n
    · rw [if_pos hm, one_mul] at hc ⊢
      apply (div_le_iff₀ hTR).mpr
      calc
        _ ≤ (T : ℝ) * Nat.gcd a M / a + 1 := hc
        _ = _ := by field_simp
    · rw [if_neg hm, zero_mul] at hc ⊢
      apply (div_le_div_of_nonneg_right hc hTR.le).trans
      simp only [zero_div, zero_add]
      positivity
  · have he : ((Icc (1 : ℤ) (T : ℤ)).filter fun t => (a : ℤ) ∣ n + t * M) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htI, hdiv⟩ := Finset.mem_filter.mp ht
      have hb := hcoords t htI
      have haX : (X : ℤ) < a := by exact_mod_cast (Nat.lt_of_not_ge hcut)
      exact not_dvd_of_positive_lt hb.1 (hb.2.trans_lt haX) hdiv
    rw [he, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hcut, add_zero]
    split_ifs <;> positivity

/-- The independent progression parameter t gives exactly the error
1/T; the compatibility condition may be averaged against an arbitrary
finite distribution over m. -/
theorem product_progression_proportion_le {α : Type*} (R : Finset α)
    (hR : R.Nonempty) {a T : ℕ} (ha : 0 < a) (hT : 0 < T)
    (L : ℕ) (n : α → ℤ) (p₀ : ℝ)
    (hcompat : ((R.filter fun m => (Nat.gcd a L : ℤ) ∣ n m).card : ℝ) / R.card ≤ p₀) :
    (((R ×ˢ Icc (1 : ℤ) (T : ℤ)).filter fun x =>
      (a : ℤ) ∣ n x.1 + x.2 * L).card : ℝ) /
      (R ×ˢ Icc (1 : ℤ) (T : ℤ)).card ≤
        p₀ * (Nat.gcd a L : ℝ) / a + 1 / T := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hRR : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr hR
  have hI : Icc (1 : ℤ) (T : ℤ) = Ico 1 (1 + (T : ℤ)) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hpoint (m : α) :
      (((Icc (1 : ℤ) (T : ℤ)).filter fun t => (a : ℤ) ∣ n m + t * L).card : ℝ) / T ≤
        (if (Nat.gcd a L : ℤ) ∣ n m then (Nat.gcd a L : ℝ) / a else 0) + 1 / T := by
    have hc := progression_dvd_count_le (M := L) ha (n m) 1 T
    rw [← hI] at hc
    by_cases hm : (Nat.gcd a L : ℤ) ∣ n m
    · rw [if_pos hm, one_mul] at hc
      rw [if_pos hm]
      apply (div_le_iff₀ hTR).mpr
      calc
        _ ≤ (T : ℝ) * Nat.gcd a L / a + 1 := hc
        _ = ((Nat.gcd a L : ℝ) / a + 1 / T) * T := by field_simp
    · rw [if_neg hm, zero_mul] at hc
      rw [if_neg hm, zero_add]
      apply (div_le_div_of_nonneg_right hc hTR.le).trans
      simp only [zero_div]
      positivity
  have he' :
      (((R ×ˢ Icc (1 : ℤ) (T : ℤ)).filter fun x =>
        (a : ℤ) ∣ n x.1 + x.2 * L).card : ℝ) /
        (R ×ˢ Icc (1 : ℤ) (T : ℤ)).card =
      (∑ m ∈ R, (((Icc (1 : ℤ) (T : ℤ)).filter fun t =>
        (a : ℤ) ∣ n m + t * L).card : ℝ) / T) / R.card := by
    have hecard : ((R ×ˢ Icc (1 : ℤ) (T : ℤ)).filter fun x =>
        (a : ℤ) ∣ n x.1 + x.2 * L).card =
      ∑ m ∈ R, ((Icc (1 : ℤ) (T : ℤ)).filter fun t => (a : ℤ) ∣ n m + t * L).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    rw [hecard, Finset.card_product, Nat.cast_sum, Nat.cast_mul,
      int_positive_interval_card, ← Finset.sum_div]
    ring
  rw [he']
  calc
    _ ≤ (∑ m ∈ R,
        ((if (Nat.gcd a L : ℤ) ∣ n m then (Nat.gcd a L : ℝ) / a else 0) + 1 / T)) / R.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun m _ => hpoint m)) hRR.le
    _ = (((R.filter fun m => (Nat.gcd a L : ℤ) ∣ n m).card : ℝ) / R.card) *
        (Nat.gcd a L : ℝ) / a + 1 / T := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcompat (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) le_rfl

end LambertDigits.Thin

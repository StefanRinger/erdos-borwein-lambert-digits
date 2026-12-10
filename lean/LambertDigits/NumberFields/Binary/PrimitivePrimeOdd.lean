import LambertDigits.NumberFields.Binary.CyclotomicLower
import LambertDigits.NumberFields.Binary.CyclotomicMultiplicity

/-! # A primitive binary prime divisor for every odd index at least three

This is the elementary odd-index theorem proved in Section of the checked
completion. It is proved here, rather than taken as an external input.
-/
noncomputable section
open Polynomial Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

private theorem binary_growth_after_four (k : ℕ) (hk : 4 ≤ k) :
    (k : ℝ) + 1 < (5 : ℝ) / 12 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | @succ k hk ih =>
    rw [pow_succ]
    push_cast
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith

/-- The cyclotomic value exceeds every prime divisor of a positive odd index at least three. -/
theorem twoCyclotomic_gt_prime_divisor_of_odd {n p : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) (hp : p.Prime) (hpn : p ∣ n) : p < twoCyclotomic n := by
  have hn0 : 0 < n := by omega
  have hφ : p - 1 ≤ n.totient := by
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hn0) (Nat.totient_dvd_of_dvd hpn)
    simpa only [Nat.totient_prime hp] using h
  have hl := twoCyclotomic_lower_of_odd hn0 hodd
  by_cases hp3 : p = 3
  · subst p
    by_cases hn3 : n = 3
    · subst n
      letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      norm_num [twoCyclotomic, cyclotomic_prime, Finset.sum_range_succ]
    · have hφ3 : 3 ≤ n.totient := by
        by_contra h
        have hφ2 : n.totient = 2 := by omega
        have he := Nat.eq_or_eq_of_totient_eq_totient hpn
          (by rw [hφ2, Nat.totient_prime Nat.prime_three])
        rcases he with he | he
        · exact hn3 he.symm
        · have hn6 : n = 6 := by omega
          obtain ⟨k, hk⟩ := hodd
          omega
      have hpow : (2 : ℝ) ^ 3 ≤ 2 ^ n.totient := pow_le_pow_right₀ (by norm_num) hφ3
      have hr : (3 : ℝ) < twoCyclotomic n := by norm_num at hpow; linarith
      exact_mod_cast hr
  · have hpodd : Odd p := hodd.of_dvd_nat hpn
    have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      obtain ⟨k, hk⟩ := hpodd
      omega
    have hnum := binary_growth_after_four (p - 1) (by omega)
    have he : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast Nat.sub_add_cancel hp.one_lt.le
    rw [he] at hnum
    have hpow : (2 : ℝ) ^ (p - 1) ≤ 2 ^ n.totient := pow_le_pow_right₀ (by norm_num) hφ
    have hr : (p : ℝ) < twoCyclotomic n := by linarith
    exact_mod_cast hr

/-- Every odd `n≥3` has an actual prime of multiplicative order `n` for two. -/
theorem exists_prime_order_two_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ orderOf (2 : ZMod p) = n := by
  have hn0 : 0 < n := by omega
  have hgt : 1 < twoCyclotomic n := by
    have h := sub_one_pow_totient_lt_cyclotomic_eval (by omega : 2 ≤ n)
      (by norm_num : (1 : ℝ) < 2)
    rw [← twoCyclotomic_realCast] at h
    norm_num at h
    exact_mod_cast h
  by_contra h
  push_neg at h
  have hnoprim (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ twoCyclotomic n) :
      orderOf (2 : ZMod p) ≠ n := by
    have hp2 : 2 < p := by
      have hpne := twoCyclotomic_prime_ne_two hn0 hp hpdvd
      have hpge := hp.two_le
      omega
    exact h p hp hp2
  obtain ⟨p, hp, hpn, he⟩ := twoCyclotomic_eq_prime_of_no_primitive hn0 hgt hnoprim
  have hl := twoCyclotomic_gt_prime_divisor_of_odd hn hodd hp hpn
  rw [he] at hl
  exact lt_irrefl _ hl

/-- Divisibility of a binary Mersenne value is the exact multiplicative-order condition. -/
theorem prime_dvd_two_pow_sub_one_iff_order_dvd (p e : ℕ) :
    p ∣ 2 ^ e - 1 ↔ orderOf (2 : ZMod p) ∣ e := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

end LambertDigits.NumberFields.Binary
#print axioms LambertDigits.NumberFields.Binary.exists_prime_order_two_of_odd

import LambertDigits.Thin.EulerWeight
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Roughness and the two gcd quotients in Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- n is z-rough if and only if no prime factor of n is at most z. -/
def IsZRough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

theorem isZRough_iff_no_small_prime_divisor (z n : ℕ) :
    IsZRough z n ↔ ∀ p ∈ smallPrimes z, ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    exact (not_lt_of_ge (mem_smallPrimes.mp hp).2) (h p (mem_smallPrimes.mp hp).1 hpn)
  · intro h p hp hpn
    by_contra hz
    exact h p (mem_smallPrimes.mpr ⟨hp, by omega⟩) hpn

theorem isZRough_iff_coprime_smallPrimeProduct (z n : ℕ) :
    IsZRough z n ↔ Nat.Coprime n (smallPrimeProduct z) := by
  rw [isZRough_iff_no_small_prime_divisor]
  unfold smallPrimeProduct
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    exact ((mem_smallPrimes.mp hp).1.coprime_iff_not_dvd.mpr (h p hp)).symm
  · intro h p hp
    exact (mem_smallPrimes.mp hp).1.coprime_iff_not_dvd.mp (h p hp).symm

theorem isZRough_mono_of_dvd {z m n : ℕ} (h : IsZRough z n) (hmn : m ∣ n) :
    IsZRough z m := fun p hp hpm => h p hp (hpm.trans hmn)

theorem isZRough_gt {z n : ℕ} (hn : 1 < n) (h : IsZRough z n) : z < n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact (h p hp hpn).trans_le (Nat.le_of_dvd (by omega) hpn)

theorem one_lt_div_gcd_of_not_dvd {a b : ℕ} (ha : 0 < a) (hab : ¬ a ∣ b) :
    1 < a / Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hq : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  by_contra hbad
  have heq : a / Nat.gcd a b = 1 := by omega
  have hmul := Nat.mul_div_cancel' hga
  rw [heq, mul_one] at hmul
  apply hab
  rw [← hmul]
  exact Nat.gcd_dvd_right a b

/-- The lower bound for h = a/gcd(a,b) in Σ₁. -/
theorem sparse_first_quotient_gt {z a b : ℕ} (ha : 0 < a) (hab : ¬ a ∣ b)
    (hrough : IsZRough z (a / Nat.gcd a b)) :
    z < a / Nat.gcd a b :=
  isZRough_gt (one_lt_div_gcd_of_not_dvd ha hab) hrough

theorem sparse_common_gcd_dvd_gcd (a b M : ℕ) :
    Nat.gcd (Nat.gcd a b) M ∣ Nat.gcd a M :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left (Nat.gcd a b) M).trans (Nat.gcd_dvd_left a b))
    (Nat.gcd_dvd_right (Nat.gcd a b) M)

/-- The lower bound for w = a/gcd(a,b,M) in Σ₂. -/
theorem sparse_second_quotient_gt {z a b M : ℕ} (ha : 0 < a) (haM : ¬ a ∣ M)
    (hrough : IsZRough z (a / Nat.gcd a M)) :
    z < a / Nat.gcd (Nat.gcd a b) M := by
  have hgM : Nat.gcd a M ∣ a := Nat.gcd_dvd_left a M
  have hdg : Nat.gcd (Nat.gcd a b) M ∣ Nat.gcd a M := sparse_common_gcd_dvd_gcd a b M
  have hda : Nat.gcd (Nat.gcd a b) M ∣ a := hdg.trans hgM
  have hd : 0 < Nat.gcd (Nat.gcd a b) M := Nat.pos_of_dvd_of_pos hda ha
  have hq : 0 < a / Nat.gcd (Nat.gcd a b) M := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hquot : a / Nat.gcd a M ∣ a / Nat.gcd (Nat.gcd a b) M :=
    Nat.div_dvd_div_left hgM hdg
  exact (isZRough_gt (one_lt_div_gcd_of_not_dvd ha haM) hrough).trans_le
    (Nat.le_of_dvd hq hquot)

end LambertDigits.Thin

import LambertDigits.Thin.DisksModulus

/-!
# Divisor patterns in the slice window

The exclusion condition `c a = 0` for every shifted divisor a > H is
the possibly stronger exceptional event controlled by the later finite
union bound. It costs exactly the same upper bound as the large-prime-divisor
event excluded in the paper.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- At p the valuation drops by one; at every other small prime it
stays the same. Exactly the top p-slice is removed. -/
theorem small_dvd_iff_after_valuation_drop {H a n n' p v : ℕ}
    (ha : a ≠ 0) (haH : a ≤ H) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hv : 1 ≤ v) (hnv : n.factorization p = v) (hn'v : n'.factorization p = v - 1)
    (hfac : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ H → ℓ ≠ p →
      n.factorization ℓ = n'.factorization ℓ) :
    a ∣ n' ↔ a ∣ n ∧ a.factorization p ≠ v := by
  constructor
  · intro hd
    have hle : a.factorization p ≤ v - 1 := by
      rw [← hn'v]
      exact (Nat.factorization_le_iff_dvd ha hn').mpr hd p
    refine ⟨?_, by omega⟩
    apply dvd_of_factorization_le_on_prime_factors ha hn' hn hd
    intro ℓ hℓ hℓa
    by_cases hℓp : ℓ = p
    · subst ℓ
      rw [hnv, hn'v]
      omega
    · exact (hfac ℓ hℓ ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hℓa).trans haH) hℓp).ge
  · rintro ⟨hd, hne⟩
    apply (Nat.factorization_prime_le_iff_dvd ha hn').mp
    intro ℓ hℓ
    by_cases hℓp : ℓ = p
    · subst ℓ
      rw [hn'v]
      have hle : a.factorization p ≤ v := by
        rw [← hnv]
        exact (Nat.factorization_le_iff_dvd ha hn).mpr hd p
      omega
    · by_cases hℓa : ℓ ∣ a
      · rw [← hfac ℓ hℓ ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hℓa).trans haH) hℓp]
        exact (Nat.factorization_le_iff_dvd ha hn).mpr hd ℓ
      · rw [Nat.factorization_eq_zero_of_not_dvd hℓa]
        exact Nat.zero_le _

/-- Equal small-prime valuations and no new large support divisor
give equal full divisor-coefficient sums. -/
theorem divisor_sums_eq_of_cutoff_and_factorization {c : ℕ → ℤ} {H n n' : ℕ}
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hnH : n ≤ H)
    (hcut : ∀ a : ℕ, H < a → a ∣ n' → c a = 0)
    (hfac : ∀ p : ℕ, p.Prime → p ≤ H → n.factorization p = n'.factorization p) :
    (∑ a ∈ n.divisors, c a) = ∑ a ∈ n'.divisors, c a := by
  apply sum_divisors_eq_of_support_dvd_iff hn hn'
  intro a hca
  by_cases ha : a = 0
  · simp only [ha, zero_dvd_iff, hn, hn']
  · by_cases haH : a ≤ H
    · exact small_dvd_iff_of_factorization_eq ha haH hn hn' hfac
    · have hHa : H < a := by omega
      constructor
      · intro hd
        have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hnH
        omega
      · intro hd
        exact (hca (hcut a hHa hd)).elim

/-- The central divisor-coefficient difference is exactly the removed slice. -/
theorem divisor_sums_sub_eq_slice_of_cutoff_and_factorization
    {c : ℕ → ℤ} {H n n' p v : ℕ}
    (hn : n ≠ 0) (hn' : n' ≠ 0) (hnH : n ≤ H) (hv : 1 ≤ v)
    (hnv : n.factorization p = v) (hn'v : n'.factorization p = v - 1)
    (hcut : ∀ a : ℕ, H < a → a ∣ n' → c a = 0)
    (hfac : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ H → ℓ ≠ p →
      n.factorization ℓ = n'.factorization ℓ) :
    (∑ a ∈ n.divisors, c a) - (∑ a ∈ n'.divisors, c a) = sliceSum c p v n := by
  apply sum_divisors_sub_eq_slice_of_support_dvd_iff hn hn'
  intro a hca
  by_cases ha : a = 0
  · simp only [ha, zero_dvd_iff, hn, hn', false_and]
  · by_cases haH : a ≤ H
    · exact small_dvd_iff_after_valuation_drop ha haH hn hn' hv hnv hn'v hfac
    · have hHa : H < a := by omega
      constructor
      · intro hd
        exact (hca (hcut a hHa hd)).elim
      · rintro ⟨hd, _⟩
        have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hnH
        omega

/-- The actual slice modulus reproduces the divisor pattern away from
the center once both explicit finite exceptions are excluded. -/
theorem sliceModulus_offcenter_sum {c : ℕ → ℤ} {p v m i₀ I i H t : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hm : 0 < m) (hmv : m.factorization p = v)
    (hi₀m : i₀ ≤ m) (hi₀I : i₀ ≤ I) (hi : 1 ≤ i) (hiI : i ≤ I)
    (hii₀ : i ≠ i₀) (hIp : I < p ^ v) (hnH : m - i₀ + i ≤ H)
    (hpGood : ¬ p ^ v ∣ m - i₀ + i + t * sliceModulus p v H)
    (hcut : ∀ a : ℕ, H < a → a ∣ m - i₀ + i + t * sliceModulus p v H → c a = 0) :
    (∑ a ∈ (m - i₀ + i).divisors, c a) =
      ∑ a ∈ (m - i₀ + i + t * sliceModulus p v H).divisors, c a := by
  apply divisor_sums_eq_of_cutoff_and_factorization (by omega) (by omega) hnH hcut
  intro ℓ hℓ hℓH
  by_cases hℓp : ℓ = p
  · subst ℓ
    exact (sliceModulus_offcenter_factorization hp hv hm hmv hi₀m hi₀I hi hiI hii₀ hIp H t hpGood).symm
  · exact (sliceModulus_other_factorization v t hℓ hℓH hℓp (by omega) hnH).symm

/-- The actual central difference under the same finite exclusion. -/
theorem sliceModulus_center_sum {c : ℕ → ℤ} {p v m H t : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hm : 0 < m) (hmv : m.factorization p = v)
    (hmH : m ≤ H) (ht : 0 < t) (hpt : ¬ p ∣ t)
    (hcut : ∀ a : ℕ, H < a → a ∣ m + t * sliceModulus p v H → c a = 0) :
    (∑ a ∈ m.divisors, c a) -
      (∑ a ∈ (m + t * sliceModulus p v H).divisors, c a) = sliceSum c p v m := by
  apply divisor_sums_sub_eq_slice_of_cutoff_and_factorization hm.ne' (by omega) hmH hv hmv
    (sliceModulus_center_factorization hp hv hm ht hpt hmv H) hcut
  intro ℓ hℓ hℓH hℓp
  exact (sliceModulus_other_factorization v t hℓ hℓH hℓp hm hmH).symm

end LambertDigits.Thin

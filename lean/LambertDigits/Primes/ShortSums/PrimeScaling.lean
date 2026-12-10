import LambertDigits.Primes.ShortSums.PrimeFamily

/-! # A prime family at scale N^(1/k), with an absolute threshold exponent -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem root_gt_nat_power {k C N : ℕ} (hk : 1 ≤ k)
    (hN : (k : ℝ) ^ (C * k) < N) :
    (k : ℝ) ^ C < (N : ℝ) ^ (1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hroot := Real.rpow_lt_rpow (by positivity : 0 ≤ (k : ℝ) ^ (C * k))
    hN (show 0 < 1 / (k : ℝ) by positivity)
  have hcalc : ((k : ℝ) ^ (C * k)) ^ (1 / (k : ℝ)) = (k : ℝ) ^ C := by
    rw [← Real.rpow_natCast _ (C * k), ← Real.rpow_mul hk0.le]
    have he : ((C * k : ℕ) : ℝ) * (1 / (k : ℝ)) = (C : ℝ) := by
      push_cast
      field_simp
    rw [he, Real.rpow_natCast]
  rwa [hcalc] at hroot

theorem nat_lt_primePower_of_root_lt {k N p : ℕ} (hk : 1 ≤ k)
    (hp : (N : ℝ) ^ (1 / (k : ℝ)) < p) : N < p ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hpow : ((N : ℝ) ^ (1 / (k : ℝ))) ^ k < (p : ℝ) ^ k :=
    pow_lt_pow_left₀ hp (Real.rpow_nonneg (Nat.cast_nonneg N) _) hk0
  have hroot : ((N : ℝ) ^ (1 / (k : ℝ))) ^ k = N := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hk0
  rw [hroot] at hpow
  exact_mod_cast hpow

/-- One uniform family suffices simultaneously for conditioning,
lifting, and the numerical recursion budget. -/
theorem exists_primeFamily_rootScale :
    ∃ C : ℕ, 16 ≤ C ∧ ∀ k N : ℕ, 2 ≤ k → (k : ℝ) ^ (C * k) < N →
      ∃ P : Finset ℕ, P.card = k ^ 3 ∧
        ∀ p ∈ P, p.Prime ∧ k < p ∧ N < p ^ k ∧
          (N : ℝ) ^ (1 / (k : ℝ)) < p ∧
          (p : ℝ) ≤ 16 * (N : ℝ) ^ (1 / (k : ℝ)) := by
  obtain ⟨C₀, hC₀, hfamily⟩ := exists_primeFamily_sixteen
  refine ⟨C₀ + 16, by omega, ?_⟩
  intro k N hk hN
  let R : ℝ := (N : ℝ) ^ (1 / (k : ℝ))
  let m := Nat.floor R
  have hR0 : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hroot : (k : ℝ) ^ (C₀ + 16) < R := root_gt_nat_power (by omega) hN
  have hsmall : (k : ℝ) ^ C₀ ≤ (k : ℝ) ^ (C₀ + 16) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by omega)
  have hmf : k ^ C₀ ≤ m := Nat.le_floor (by
    exact_mod_cast hsmall.trans hroot.le)
  obtain ⟨P, hPc, hP⟩ := hfamily k m hk hmf
  refine ⟨P, hPc, ?_⟩
  intro p hp
  obtain ⟨hmp, hpm, hprime⟩ := hP p hp
  have hkp : k < p := by
    have hkpow : k ≤ k ^ C₀ := by
      calc
        k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ C₀ := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt (hkpow.trans hmf) hmp
  have hRp : R < p := Nat.lt_of_floor_lt hmp
  have hpR : (p : ℝ) ≤ 16 * R := by
    have hpmR : (p : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hpm
    exact hpmR.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hR0) (by norm_num))
  exact ⟨hprime, hkp, nat_lt_primePower_of_root_lt (by omega) hRp, hRp, hpR⟩

#print axioms exists_primeFamily_rootScale

end LambertDigits.Primes.ShortSums

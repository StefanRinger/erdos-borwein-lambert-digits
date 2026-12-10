import LambertDigits.NumberFields.Binary.CyclotomicPrimeStructure
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factors

/-! # Imprimitive binary cyclotomic divisors occur only once

The proof uses the polynomial divisibility by a geometric sum and the
elementary odd-prime lifting-the-exponent lemma already in Mathlib.
-/
noncomputable section
open Polynomial Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- A proper-divisor quotient of `2^n-1` contains the literal cyclotomic value. -/
theorem twoCyclotomic_dvd_geometric {d p : ℕ} (hd : 0 < d) (hp : 1 < p) :
    ((cyclotomic (d * p) ℤ).eval 2) ∣
      ∑ i ∈ range p, ((2 : ℤ) ^ d) ^ i * (1 : ℤ) ^ (p - 1 - i) := by
  have hmem : d ∈ (d * p).properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_mul_right d p, by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp hd⟩
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h := map_dvd (evalRingHom (2 : ℤ)) hpoly
  change (((X ^ d - 1) * cyclotomic (d * p) ℤ).eval 2) ∣
    ((X ^ (d * p) - 1 : ℤ[X]).eval 2) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  have hne : (2 : ℤ) ^ d - 1 ≠ 0 := by
    have hpow : (1 : ℤ) < 2 ^ d := one_lt_pow₀ (by norm_num) hd.ne'
    omega
  rw [pow_mul, ← one_pow p, ← geom_sum₂_mul, mul_comm
    (∑ i ∈ range p, ((2 : ℤ) ^ d) ^ i * 1 ^ (p - 1 - i))] at h
  simp only [one_pow] at h ⊢
  exact (mul_dvd_mul_iff_left hne).mp h

/-- The square of an imprimitive cyclotomic prime does not divide the value. -/
theorem twoCyclotomic_imprimitive_square_not_dvd {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hdiv : p ∣ twoCyclotomic n)
    (himp : orderOf (2 : ZMod p) ≠ n) : ¬p ^ 2 ∣ twoCyclotomic n := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := twoCyclotomic_prime_order_shape hn hp hdiv
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp only [hk0, pow_zero, one_mul] at hk
    exact himp hk.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  let d := p ^ j * orderOf (2 : ZMod p)
  have hnd : n = d * p := by
    dsimp [d]
    rw [hk, pow_succ]
    ring
  have hd : 0 < d := by
    have hmul : 0 < d * p := hnd ▸ hn
    by_contra h
    have hd0 : d = 0 := by omega
    simp only [hd0, zero_mul] at hmul
    omega
  have horder : orderOf (2 : ZMod p) ∣ d := dvd_mul_left _ _
  have hpow : (2 : ZMod p) ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp horder
  have hsub : (p : ℤ) ∣ (2 : ℤ) ^ d - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hpow, sub_self]
  have hbase : ¬(p : ℤ) ∣ (2 : ℤ) ^ d := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    simpa only [Int.cast_pow, Int.cast_ofNat, hpow, one_ne_zero] using hz
  have hpodd : Odd p := hp.odd_of_ne_two (twoCyclotomic_prime_ne_two hn hp hdiv)
  have he := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp)
    hpodd hsub hbase (y := (1 : ℤ))
  have hnodvd := (emultiplicity_eq_coe.mp he).2
  intro hsq
  apply hnodvd
  have hi : ((p : ℤ) ^ 2) ∣ (cyclotomic n ℤ).eval 2 := by
    simpa only [Nat.cast_pow] using (Int.natCast_dvd.mpr hsq)
  rw [hnd] at hi
  exact hi.trans (twoCyclotomic_dvd_geometric hd hp.one_lt)

/-- If no primitive prime occurs, the entire cyclotomic value is a single prime divisor of the index. -/
theorem twoCyclotomic_eq_prime_of_no_primitive {n : ℕ} (hn : 0 < n)
    (hgt : 1 < twoCyclotomic n)
    (hnoprim : ∀ p : ℕ, p.Prime → p ∣ twoCyclotomic n → orderOf (2 : ZMod p) ≠ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ twoCyclotomic n = p := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgt)
  have himp := hnoprim p hp hpdvd
  have hmax := twoCyclotomic_imprimitive_largest hn hp hpdvd himp
  have hunique {q : ℕ} (hq : q.Prime) (hqdvd : q ∣ twoCyclotomic n) : q = p := by
    have hqmax := twoCyclotomic_imprimitive_largest hn hq hqdvd (hnoprim q hq hqdvd)
    exact le_antisymm (hmax.2 q hq hqmax.1) (hqmax.2 p hp hmax.1)
  let k := (twoCyclotomic n).primeFactorsList.length
  have hk : twoCyclotomic n = p ^ k :=
    Nat.eq_prime_pow_of_unique_prime_dvd (twoCyclotomic_pos n).ne' hunique
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp only [hk0, pow_zero] at hk
    omega
  have hsq := twoCyclotomic_imprimitive_square_not_dvd hn hp hpdvd himp
  have hk1 : k = 1 := by
    by_contra h
    have hk2 : 2 ≤ k := by omega
    apply hsq
    rw [hk]
    exact pow_dvd_pow p hk2
  refine ⟨p, hp, hmax.1, ?_⟩
  simpa only [hk1, pow_one] using hk

end LambertDigits.NumberFields.Binary
#print axioms LambertDigits.NumberFields.Binary.twoCyclotomic_imprimitive_square_not_dvd
#print axioms LambertDigits.NumberFields.Binary.twoCyclotomic_eq_prime_of_no_primitive

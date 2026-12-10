import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Primes.Shifted.DilatedMoments
import LambertDigits.Divisors.FiniteField
import Mathlib.FieldTheory.Finite.Basic

/-! # The doubling obstruction for translated prime indices

Fermat's theorem prevents a complete positive doubling chain of shifted
primes. This is a finite arithmetic alternative to the counting argument
in the proof of  `cor:pisot-prime-shifts`.
-/

noncomputable section
open Finset LambertDigits.Divisors
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- A translated prime above two cannot remain prime along every doubling
of its positive translated index. -/
theorem shifted_prime_doubling_obstruction (s : ℤ) {a p : ℕ}
    (ha : 0 < a) (hp : p.Prime) (hp2 : 2 < p) (hpa : (a : ℤ)=(p : ℤ)+s) :
    ∃ k : ℕ, a*2^k ∉ positiveShiftedPrimes s := by
  refine ⟨p-1, ?_⟩
  rintro ⟨hpos, q, hq, heq⟩
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by norm_num) hd)
  have hF := ZMod.pow_card_sub_one_eq_one htwo
  have hbase : (a : ZMod p)=(s : ZMod p) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) hpa
    simpa only [Int.cast_natCast, Int.cast_add, ZMod.natCast_self, zero_add] using hh
  have hmod : (q : ZMod p)=0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) heq
    simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hh
    rw [hF, mul_one, hbase] at hh
    exact add_right_cancel (show (q : ZMod p)+(s : ZMod p)=0+(s : ZMod p) by
      simpa only [zero_add] using hh.symm)
  have hdiv : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hmod
  have hqp : q=p := (hq.dvd_iff_eq hp.ne_one).mp hdiv
  have hpow : 1 < (2 : ℕ)^(p-1) := one_lt_pow₀ (by norm_num) (by omega)
  have hlt : a < a*2^(p-1) := by nlinarith
  have hltZ : (a : ℤ) < (a*2^(p-1) : ℕ) := by exact_mod_cast hlt
  rw [hqp, ← hpa] at heq
  exact (ne_of_lt hltZ) heq.symm

/-- `cor:pisot-prime-shifts`: every infinite subset of positive
translated prime indices has an infinite doubling-difference support. -/
theorem doubling_difference_infinite {s : ℤ} {A : Set ℕ}
    (hA : A.Infinite) (hsub : A ⊆ positiveShiftedPrimes s) :
    (Function.support (fun a =>
      indicatorCoefficients A a-dilateCoefficient 2 (indicatorCoefficients A) a)).Infinite := by
  by_contra hnot
  have hfin : (Function.support (fun a =>
      indicatorCoefficients A a-dilateCoefficient 2 (indicatorCoefficients A) a)).Finite :=
    Set.not_infinite.mp hnot
  obtain ⟨N, hN, hcut⟩ := finite_support_cutoff hfin
  obtain ⟨a, haA, ha⟩ := hA.exists_gt (max N (s.natAbs+3))
  have hNa : N<a := lt_of_le_of_lt (le_max_left _ _) ha
  have hsa : s.natAbs+3<a := lt_of_le_of_lt (le_max_right _ _) ha
  obtain ⟨ha0, p, hp, hpa⟩ := hsub haA
  have hp2 : 2<p := by
    have hsn : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
    have hsaZ : (s.natAbs : ℤ)+3<(a : ℤ) := by exact_mod_cast hsa
    omega
  have hstep (n : ℕ) (hn : N<n) (hnA : n ∈ A) : 2*n ∈ A := by
    have hh := hcut (2*n) (by omega)
    have he : 2*n/2=n := Nat.mul_div_cancel_left _ (by norm_num)
    simp only [dilateCoefficient, if_pos (dvd_mul_right 2 n), he,
      indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, if_pos hnA] at hh
    by_contra hbad
    simp [hbad] at hh
  have hchain (k : ℕ) : a*2^k ∈ A := by
    induction k with
    | zero => simpa using haA
    | succ k ih =>
      have hn : N<a*2^k := hNa.trans_le (Nat.le_mul_of_pos_right a (pow_pos (by norm_num) _))
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstep _ hn ih
  obtain ⟨k, hk⟩ := shifted_prime_doubling_obstruction s ha0 hp hp2 hpa
  exact hk (hsub (hchain k))

#print axioms shifted_prime_doubling_obstruction
#print axioms doubling_difference_infinite

end LambertDigits.Primes.Shifted

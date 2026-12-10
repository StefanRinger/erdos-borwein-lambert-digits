import LambertDigits.Sieve.SieveLemmaA6
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # The existing progression sieve at the two shifted prime sites

The initial modulus is unrestricted. The two forbidden residue classes
are distinct exactly when the sieve prime does not divide the fixed
integer shift.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the numerical parameters m=2 and
k=20 satisfy the original relative sieve error hypothesis.
-/
theorem two_shift_sieve_epsilon : LambertDigits.Sieve.RelativeSieve.sieveEpsilon 2 20 ≤ 1 := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he4 : Real.exp 4 ≤ (3 : ℝ) ^ 4 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hh
  have hbase : Real.exp 1 * 2 / 20 ≤ (3 : ℝ) / 10 := by linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 * 2 / 20 by positivity) hbase 20
  unfold LambertDigits.Sieve.RelativeSieve.sieveEpsilon
  norm_num only [Nat.cast_ofNat, mul_div_assoc]
  calc
    _ ≤ 4 * (3 : ℝ) ^ 4 * ((3 : ℝ) / 10) ^ 20 := by gcongr; linarith
    _ ≤ 1 := by norm_num

/-- `lem:shifted-omega`: the actual two-site survivors in a
finite progression, with all original sample points retained.
-/
def twoShiftSurvivors (a s : ℤ) (Q X : ℕ) (P : Finset ℕ) : Finset ℤ :=
  (LambertDigits.Sieve.progressionSet a Q X).filter fun n =>
    ∀ p ∈ P, ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ n+s

/-- `lem:shifted-omega`: the two sites zero and s are
incongruent at every prime which does not divide s.
-/
theorem two_sites_incongruent (s : ℤ) {p : ℕ} (hs : ¬ (p : ℤ) ∣ s)
    (i j : Fin 2) (hij : i ≠ j) :
    ¬ Int.ModEq (p : ℤ) (![0,s] i) (![0,s] j) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change ¬ Int.ModEq (p : ℤ) 0 s
    simpa only [Int.modEq_iff_dvd, sub_zero] using hs
  · change ¬ Int.ModEq (p : ℤ) s 0
    simpa only [Int.modEq_iff_dvd, zero_sub, dvd_neg] using hs
  · exact (hij rfl).elim

/-- `lem:shifted-omega`: the full printed progression sieve
gives the required two-shift upper bound with an arbitrary initial modulus.
-/
theorem two_shift_sieve_upper (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (hupper : z ≤ N ^ (1 / 176 : ℝ))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧
      max 4 LambertDigits.Sieve.RelativeSieve.sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (Q X : ℕ) (hQ : 0 < Q) (hPQ : ∀ p ∈ P, p.Coprime Q)
    (a s : ℤ) (hs : ∀ p ∈ P, ¬ (p : ℤ) ∣ s) :
    ((twoShiftSurvivors a s Q X P).card : ℝ) ≤
      2 * (X : ℝ) * (∏ p ∈ P, (1 - 2 / (p : ℝ))) +
        N ^ (1 / 4 : ℝ) * (Real.log N) ^ 3 := by
  have hupper' : z ≤ N ^ ((8 * (20 : ℝ) + 16)⁻¹) := by
    norm_num only at hupper ⊢
    exact hupper
  have hP' : ∀ p ∈ P, p.Prime ∧
      max (2 * (2 : ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold < (p : ℝ) ∧
        (p : ℝ) ≤ z := by norm_num only at *; exact hP
  have h := LambertDigits.Sieve.sieve_lemma_a6_progression N z hN hlog hz
    2 20 (by norm_num) (by norm_num) (by norm_num) two_shift_sieve_epsilon
    hupper' P hP' Q X hQ hPQ a ![0,s]
    (fun p hp i j hij => two_sites_incongruent s (hs p hp) i j hij)
  have hsample : ((LambertDigits.Sieve.progressionSet a Q X).filter
      (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ (∏ i : Fin 2, (n + ![0,s] i)))) =
      twoShiftSurvivors a s Q X P := by
    apply Finset.filter_congr
    intro n hn
    apply forall_congr' fun p => forall_congr' fun hp => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, (Nat.prime_iff_prime_int.mp (hP p hp).1).dvd_mul, not_or]
  rw [hsample] at h
  norm_num only [Nat.cast_ofNat] at h
  have hprod : 0 ≤ ∏ p ∈ P, (1 - 2 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp4 : (4 : ℝ) < p := (le_max_left _ _).trans_lt (hP p hp).2.1
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
  have hmain : 0 ≤ (X : ℝ) * ∏ p ∈ P, (1 - 2 / (p : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg X) hprod
  have herror : (LambertDigits.Sieve.RelativeSieve.sieveEpsilon 2 20 / 2) * (X : ℝ) *
      (∏ p ∈ P, (1 - 2 / (p : ℝ))) ≤ (X : ℝ) * ∏ p ∈ P, (1 - 2 / (p : ℝ)) := by
    calc
      _ = (LambertDigits.Sieve.RelativeSieve.sieveEpsilon 2 20 / 2) *
          ((X : ℝ) * ∏ p ∈ P, (1 - 2 / (p : ℝ))) := by ring
      _ ≤ 1 * ((X : ℝ) * ∏ p ∈ P, (1 - 2 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith [two_shift_sieve_epsilon]) hmain
      _ = _ := one_mul _
  have hleft := (le_abs_self (((twoShiftSurvivors a s Q X P).card : ℝ) -
    (X : ℝ) * ∏ p ∈ P, (1 - 2 / (p : ℝ)))).trans h
  linarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.two_shift_sieve_epsilon
#print axioms LambertDigits.Primes.Shifted.two_sites_incongruent
#print axioms LambertDigits.Primes.Shifted.two_shift_sieve_upper

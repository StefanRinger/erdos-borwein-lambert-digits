import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Prime divisors of the binary cyclotomic value

The characteristic-prime cyclotomic identity determines every possible
imprimitive divisor without a prime-distribution theorem.
-/
noncomputable section
open Polynomial Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The positive integral cyclotomic value at two. -/
def twoCyclotomic (n : ℕ) : ℕ := ((cyclotomic n ℤ).eval 2).natAbs

theorem twoCyclotomic_pos (n : ℕ) : 0 < twoCyclotomic n := by
  exact Int.natAbs_pos.mpr (ne_of_gt (cyclotomic_pos' n (by norm_num : (1 : ℤ) < 2)))

theorem twoCyclotomic_intCast (n : ℕ) :
    (twoCyclotomic n : ℤ) = (cyclotomic n ℤ).eval 2 := by
  exact Int.natAbs_of_nonneg (le_of_lt (cyclotomic_pos' n (by norm_num : (1 : ℤ) < 2)))

theorem twoCyclotomic_realCast (n : ℕ) :
    (twoCyclotomic n : ℝ) = (cyclotomic n ℝ).eval 2 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (twoCyclotomic_intCast n)
  have he := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic n ℤ) 2
  simp only [map_cyclotomic_int, Int.cast_ofNat, Int.coe_castRingHom] at he
  simpa only [Int.cast_natCast, ← he] using h

/-- Divisibility is the literal root condition after reduction modulo the prime. -/
theorem twoCyclotomic_root {n p : ℕ} (h : p ∣ twoCyclotomic n) :
    (cyclotomic n (ZMod p)).IsRoot 2 := by
  have hi : (p : ℤ) ∣ (cyclotomic n ℤ).eval 2 := Int.natCast_dvd.mpr h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hi
  change (cyclotomic n (ZMod p)).eval 2 = 0
  have he := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic n ℤ) 2
  simp only [map_cyclotomic_int, Int.cast_ofNat, Int.coe_castRingHom] at he
  exact he.trans hz

/-- Every cyclotomic prime divisor is odd. -/
theorem twoCyclotomic_prime_ne_two {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hdiv : p ∣ twoCyclotomic n) : p ≠ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime 2 p := coprime_of_root_cyclotomic hn (twoCyclotomic_root hdiv)
  intro he
  simpa only [he, Nat.coprime_self, Nat.reduceEqDiff] using hc

/-- A cyclotomic prime divisor determines the index up to a power of that prime. -/
theorem twoCyclotomic_prime_order_shape {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hdiv : p ∣ twoCyclotomic n) :
    ∃ k : ℕ, n = p ^ k * orderOf (2 : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, r, hpr, hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  letI : NeZero (r : ZMod p) := ⟨by exact mt (ZMod.natCast_eq_zero_iff r p).mp hpr⟩
  have hr : IsPrimitiveRoot (2 : ZMod p) r :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := k)).mp
      (hnr ▸ twoCyclotomic_root hdiv)
  exact ⟨k, hnr.trans (congrArg (fun r => p ^ k * r) hr.eq_orderOf)⟩

/-- The order divides `p-1`, with no unit choice left in the statement. -/
theorem two_order_dvd_prime_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  apply ZMod.orderOf_dvd_card_sub_one
  intro hz
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have he := (Nat.dvd_prime Nat.prime_two).mp hd
  exact he.elim hp.ne_one hp2

/-- An imprimitive prime is the largest prime divisor of the cyclotomic index. -/
theorem twoCyclotomic_imprimitive_largest {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hdiv : p ∣ twoCyclotomic n) (himp : orderOf (2 : ZMod p) ≠ n) :
    p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
  obtain ⟨k, hk⟩ := twoCyclotomic_prime_order_shape hn hp hdiv
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp only [hk0, pow_zero, one_mul] at hk
    exact himp hk.symm
  have hord := two_order_dvd_prime_sub_one hp (twoCyclotomic_prime_ne_two hn hp hdiv)
  constructor
  · rw [hk]
    exact dvd_mul_of_dvd_left (dvd_pow_self p hkpos.ne') _
  · intro q hq hqn
    rw [hk] at hqn
    rcases hq.dvd_mul.mp hqn with hqpow | hqr
    · have hqp := hq.dvd_of_dvd_pow hqpow
      exact Nat.le_of_dvd hp.pos hqp
    · have hqp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hqr.trans hord)
      omega

end LambertDigits.NumberFields.Binary
#print axioms LambertDigits.NumberFields.Binary.twoCyclotomic_prime_order_shape
#print axioms LambertDigits.NumberFields.Binary.twoCyclotomic_imprimitive_largest

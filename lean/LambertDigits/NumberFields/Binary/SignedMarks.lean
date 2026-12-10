import LambertDigits.NumberFields.Binary.SignedPeriodic
import LambertDigits.Binary.TypeDensityMoment

/-! # The genuine signed mark outside the standard arithmetic bad set

Case II. The test keeps the original signed unit
mark and every actual exceptional local exponent. Only a large prime
square or a saturated small prime valuation can cause an error.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- The full fixed small-prime valuation modulus. -/
def signedLocalModulus (P k : ℕ) : ℕ := ∏ p ∈ P.primesLE, p ^ (k + 1)

theorem signedLocalModulus_pos (P k : ℕ) : 0 < signedLocalModulus P k :=
  Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

instance signedLocalModulus_neZero (P k : ℕ) : NeZero (signedLocalModulus P k) :=
  ⟨(signedLocalModulus_pos P k).ne'⟩

theorem signedLocalModulus_primes {P k p : ℕ} (hp : p.Prime)
    (hd : p ∣ signedLocalModulus P k) : p ≤ P := by
  obtain ⟨r, hr, hpr⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hd
  have hdiv := hp.dvd_of_dvd_pow hpr
  have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hr)).mp hdiv
  exact heq ▸ (Nat.mem_primesLE.mp hr).1

namespace Law.PartiallyActiveData
variable {c t : ℕ} (d : Law.PartiallyActiveData c t)

/-- The original half-frequency phase, expressed without truncated subtraction. -/
def signedMarkedTest (T : ℤ → ℂ) (n : ℕ) : ℂ :=
  T (d.unitMark n) * (-1 : ℂ) ^ (d.exponent n + n)

/-- A local weight includes the actual exceptional zero valuations. -/
def signedLocalWeight (T : ℤ → ℂ) (A b : ℕ) : ℂ :=
  T (d.unitMark A) * (-1 : ℂ) ^ (d.exponent A + b)

/-- The signed finite periodic proxy used in the extra half arc. -/
def signedPeriodicMark (q P k : ℕ) (χ : DirichletCharacter ℂ q)
    (T : ℤ → ℂ) : ℕ → ℂ :=
  gcdSignedTest q (signedLocalModulus P k) χ (d.signedLocalWeight T)

theorem signedPeriodicMark_periodic (q P k : ℕ) (χ : DirichletCharacter ℂ q)
    (T : ℤ → ℂ) : Function.Periodic (d.signedPeriodicMark q P k χ T)
      (signedPeriod q (signedLocalModulus P k)) :=
  gcdSignedTest_periodic (signedLocalModulus_pos P k) χ _

theorem signedPeriodicMark_period_sum_zero (q P k : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (T : ℤ → ℂ) :
    (∑ z : ZMod (signedPeriod q (signedLocalModulus P k)),
      d.signedPeriodicMark q P k χ T z.val) = 0 :=
  gcdSignedTest_period_sum_eq_zero χ hχ _

theorem norm_signedPeriodicMark_le_one (q P k : ℕ) (χ : DirichletCharacter ℂ q)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (n : ℕ) :
    ‖d.signedPeriodicMark q P k χ T n‖ ≤ 1 := by
  apply norm_gcdSignedTest_le_one
  intro A b
  simpa only [signedLocalWeight, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    using hT (d.unitMark A)

theorem norm_signedMarkedTest_le_one (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (n : ℕ) :
    ‖d.signedMarkedTest T n‖ ≤ 1 := by
  simpa only [signedMarkedTest, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    using hT (d.unitMark n)

/-- Ordinary first exponents have their literal weighted sum. -/
theorem sum_first_exponents {m : ℕ} (hS : ∀ p ∈ m.primeFactors, p ∉ d.factors.S₀) :
    (∑ p ∈ m.primeFactors, d.e p 1) = t * d.activeOmega m := by
  rw [activeOmega, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ha : p ∈ d.factors.P₀
  · simp only [ha, if_true, (d.ordinary_one_active p ha).1]
  · simp only [ha, if_false,
      (d.ordinary_one_inactive p (Nat.prime_of_mem_primeFactors hp) (hS p hp) ha).1]

/-- On a squarefree rough quotient the character is the exact exponent sign. -/
theorem character_squarefree {q m P : ℕ} (χ : DirichletCharacter ℂ q)
    (hm : Squarefree m) (hlarge : ∀ p ∈ m.primeFactors, P < p)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (hχ : ∀ p : ℕ, p.Prime → P < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1) :
    χ (m : ZMod q) = (-1 : ℂ) ^ (t * d.activeOmega m) := by
  have hprod := congrArg (fun n : ℕ => χ (n : ZMod q)) (Nat.prod_primeFactors_of_squarefree hm)
  simp only [Nat.cast_prod, map_prod] at hprod
  rw [← hprod]
  calc
    _ = ∏ p ∈ m.primeFactors, (-1 : ℂ) ^ d.e p 1 := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hχ p (Nat.prime_of_mem_primeFactors hp) (hlarge p hp)
    _ = (-1 : ℂ) ^ (∑ p ∈ m.primeFactors, d.e p 1) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = _ := by
      rw [d.sum_first_exponents (fun p hp hs => (not_le_of_gt (hlarge p hp)) (hS p hs))]

/-- Exact agreement with the actual half-sign mark outside `badType`. -/
theorem signedPeriodicMark_eq_actual {q P k n : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℤ → ℂ) (hn : 0 < n) (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (hχ : ∀ p : ℕ, p.Prime → P < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (hgood : ¬LambertDigits.Binary.badType P k n) :
    d.signedPeriodicMark q P k χ T n = d.signedMarkedTest T n := by
  let N := signedLocalModulus P k
  have hN : N ≠ 0 := (signedLocalModulus_pos P k).ne'
  have honly : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ P :=
    fun p hp hdiv => signedLocalModulus_primes hp hdiv
  have hcap (p : ℕ) (hp : p.Prime) (hpP : p ≤ P) : n.factorization p ≤ N.factorization p := by
    have hmem : p ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hpP, hp⟩
    have hpN : p ^ (k + 1) ∣ N := Finset.dvd_prod_of_mem _ hmem
    have hk : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hpN
    have hnlt : n.factorization p < k + 1 := by
      apply lt_of_not_ge
      intro hh
      exact hgood (Or.inr ⟨p, hmem, (hp.pow_dvd_iff_le_factorization hn.ne').mpr hh⟩)
    omega
  have hsquare (p : ℕ) (hp : p.Prime) (hpP : P < p) : ¬p ^ 2 ∣ n :=
    fun hd => hgood (Or.inl ⟨p, hp, hpP, hd⟩)
  obtain ⟨hcop, hsf⟩ := LambertDigits.Additive.Model.gcd_quotient_coprime_squarefree hN hn.ne' honly hcap hsquare
  have hpf := Law.gcd_quotient_primeFactors hN hn.ne' honly hcap
  have hlarge (p : ℕ) (hp : p ∈ (n / Nat.gcd N n).primeFactors) : P < p := by
    rw [hpf] at hp
    exact (Finset.mem_filter.mp hp).2
  have havoid (p : ℕ) (hp : p ∈ d.factors.S₀) : ¬p ∣ n / Nat.gcd N n := by
    intro hd
    have hq0 : n / Nat.gcd N n ≠ 0 := hsf.ne_zero
    exact (not_le_of_gt (hlarge p ((d.factors.S₀_prime p hp).mem_primeFactors hd hq0))) (hS p hp)
  have hprod : Nat.gcd N n * (n / Nat.gcd N n) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right N n)
  have he := d.exponent_mul_squarefree hcop hsf havoid
  have hu := d.unitMark_mul_squarefree hcop hsf havoid
  rw [hprod] at he hu
  have hc := d.character_squarefree χ hsf hlarge hS hχ
  have hparity : (-1 : ℂ) ^ (n % 2) = (-1 : ℂ) ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  unfold signedPeriodicMark gcdSignedTest signedLocalWeight signedMarkedTest
  rw [Nat.gcd_comm n, hc, pow_add, hparity, hu, he, pow_add, pow_add]
  ring

#print axioms signedPeriodicMark_eq_actual
#print axioms signedPeriodicMark_period_sum_zero
end Law.PartiallyActiveData
end LambertDigits.NumberFields.Binary

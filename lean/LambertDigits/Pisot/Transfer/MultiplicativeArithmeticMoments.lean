import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned

/-!
# The existing finite moment expansions at signed offsets

The finite prime-power and outside-prime expansions are unchanged.
Their only new input is the signed AP divisibility adapter.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem ap_signed_excess_le {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (s X : ℕ) (t : ℤ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).actualExcessExpectation
      (fun n => signedArithmeticValue n t) P ≤
      (∑ pr ∈ boundedPrimePowerPairs P (Nat.log 2 X) X, 1 / (pr.1 ^ pr.2 : ℝ)) +
        2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / (apClass N Q s).card := by
  let S := apSample N Q s hQ hN
  have hn : ∀ n ∈ S.s, signedArithmeticValue n t ≠ 0 := by
    intro n hn
    have hp := hnt n hn
    have hc := signed_arithmetic_value_cast hp.le
    omega
  rw [S.actualExcessExpectation_eq_boundedPrimePower_sum
    (fun n => signedArithmeticValue n t) P X hprime hn hX]
  have hsum := sum_le_sum (s := boundedPrimePowerPairs P (Nat.log 2 X) X)
    (fun pr hpr => ap_signed_divisibility_mass_le_of_coprime hQ hN
      (pow_pos (hprime pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pos _)
      ((hcop pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pow_right pr.2)
      s t (fun n hn => (hnt n hn).le))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hcard : ((boundedPrimePowerPairs P (Nat.log 2 X) X).card : ℝ) ≤
      (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by
    exact_mod_cast boundedPrimePowerPairs_card_le P (Nat.log 2 X) X hprime
  have he := mul_le_mul_of_nonneg_right hcard
    (show (0 : ℝ) ≤ 2 / (apClass N Q s).card by positivity)
  exact hsum.trans (add_le_add le_rfl (he.trans_eq (by ring)))

theorem ap_signed_outside_count_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s X : ℕ) (t : ℤ) (P inside : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p ∉ inside → Nat.Coprime Q p)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((generalGCoefficientRecord P inside
        (signedArithmeticValue n t).factorization).outsideCount : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∉ inside ∧ p ≤ Nat.sqrt X), 1 / (p : ℝ)) +
        2 * (Nat.sqrt X : ℝ) / (apClass N Q s).card + 1 := by
  let S := apSample N Q s hQ hN
  let U := P.filter fun p => p ∉ inside
  let V := U.filter fun p => p ≤ Nat.sqrt X
  let T := U.filter fun p => ¬p ≤ Nat.sqrt X
  have hn : ∀ n ∈ S.s, signedArithmeticValue n t ≠ 0 := by
    intro n hn
    have hp := hnt n hn
    have hc := signed_arithmetic_value_cast hp.le
    omega
  have hbig := S.sum_arithmeticDivisibilityMass_le_one_large
    (fun n => signedArithmeticValue n t) T X
    (fun p hp => hprime p (mem_filter.mp (mem_filter.mp hp).1).1) hn hX
    (fun p hp => by have h := (mem_filter.mp hp).2; omega)
  have hsmall := sum_le_sum (s := V) (fun p hp =>
    ap_signed_divisibility_mass_le_of_coprime hQ hN
      (hprime p (mem_filter.mp (mem_filter.mp hp).1).1).pos
      (hcop p (mem_filter.mp (mem_filter.mp hp).1).1
        (mem_filter.mp (mem_filter.mp hp).1).2) s t (fun n hn => (hnt n hn).le))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsmall
  have hcard : V.card ≤ Nat.sqrt X := by
    have hsub : V ⊆ Ioc 0 (Nat.sqrt X) := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hprime p (mem_filter.mp (mem_filter.mp hp).1).1).pos,
        (mem_filter.mp hp).2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  have hcardR : (V.card : ℝ) ≤ Nat.sqrt X := by exact_mod_cast hcard
  have herr := mul_le_mul_of_nonneg_right hcardR
    (show (0 : ℝ) ≤ 2 / (apClass N Q s).card by positivity)
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ Nat.sqrt X)
    (fun p => S.arithmeticDivisibilityMass (fun n => signedArithmeticValue n t) p)
  rw [S.actualGeneralGOutsideCount_expectation_eq_divisibility_sum
    (fun n => signedArithmeticValue n t) P inside hprime hn, ← hsplit]
  have hV : V = P.filter (fun p => p ∉ inside ∧ p ≤ Nat.sqrt X) := by
    ext p
    simp only [V, U, mem_filter, and_assoc]
  change (∑ p ∈ V, S.arithmeticDivisibilityMass (fun n => signedArithmeticValue n t) p) +
    (∑ p ∈ T, S.arithmeticDivisibilityMass (fun n => signedArithmeticValue n t) p) ≤ _
  have hv : (V.card : ℝ) * (2 / (apClass N Q s).card) ≤
      2 * (Nat.sqrt X : ℝ) / (apClass N Q s).card :=
    herr.trans_eq (by ring)
  have hs := add_le_add (hsmall.trans (add_le_add le_rfl hv)) hbig
  simpa only [hV, S] using hs

theorem ap_signed_small_prime_power_le {N Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hp : p.Prime) (s r : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    (apSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) (p ^ (Q.factorization p + r)) ≤
      1 / (p : ℝ) ^ r + 2 / (apClass N Q s).card := by
  have hh := ap_signed_divisibility_mass_le hQ hN
    (pow_pos hp.pos (Q.factorization p + r)) s t hnt
  rw [gcd_prime_power_add_factorization hQ.ne' hp] at hh
  have hratio : ((p ^ Q.factorization p : ℕ) : ℝ) /
      ((p ^ (Q.factorization p + r) : ℕ) : ℝ) = 1 / (p : ℝ) ^ r := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_add]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  rw [hratio] at hh
  exact hh

theorem ap_signed_valuation_remainder_le {N Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hp : p.Prime) (s X : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (((signedArithmeticValue n t).factorization p - Q.factorization p : ℕ) : ℝ)) ≤
      1 / ((p : ℝ) - 1) + 2 * (Nat.log 2 X : ℝ) / (apClass N Q s).card := by
  let S := apSample N Q s hQ hN
  have hn : ∀ n ∈ S.s, signedArithmeticValue n t ≠ 0 := by
    intro n hn
    have hp := hnt n hn
    have hc := signed_arithmetic_value_cast hp.le
    omega
  have hcap : ∀ n ∈ S.s, (signedArithmeticValue n t).factorization p ≤ Nat.log 2 X :=
    fun n hn' => factorization_le_log_two hp (hn n hn') (hX n hn')
  rw [S.valuationResidualExpectation_eq_tail_sum
    (fun n => signedArithmeticValue n t) hp (Q.factorization p) (Nat.log 2 X) hn hcap]
  have hh := sum_le_sum (s := Icc 1 (Nat.log 2 X))
    (fun r _ => ap_signed_small_prime_power_le hQ hN hp s r t
      (fun n hn => (hnt n hn).le))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hh
  calc
    _ ≤ (∑ r ∈ Icc 1 (Nat.log 2 X), 1 / (p : ℝ) ^ r) +
        (Nat.log 2 X : ℝ) * (2 / (apClass N Q s).card) := hh
    _ ≤ 1 / ((p : ℝ) - 1) + (Nat.log 2 X : ℝ) * (2 / (apClass N Q s).card) :=
      add_le_add (finite_reciprocal_geometric_le hp _) le_rfl
    _ = _ := by ring

#print axioms ap_signed_excess_le
#print axioms ap_signed_outside_count_le
#print axioms ap_signed_valuation_remainder_le

end LambertDigits.Pisot.Transfer

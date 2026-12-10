import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APDivisibility
import Mathlib.Data.Nat.Sqrt

/-!
# Finite first moments of the actual AP remainder

Only possible prime powers are charged a boundary error. Their number
is at most sqrt(X)*log_2(X), since p^r<=X and r>=2 imply p<=sqrt(X).
For ordinary prime divisors, the primes above sqrt(X) contribute at most
one pointwise; thus only sqrt(X) AP boundary terms are charged. All
expectations below use the literal arithmetic AP sample and the actual
factorizations of n+offset.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

theorem boundedPrimePowerPairs_card_le (P : Finset ℕ) (L X : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    (boundedPrimePowerPairs P L X).card ≤ Nat.sqrt X * L := by
  have hsub : boundedPrimePowerPairs P L X ⊆ Ioc 0 (Nat.sqrt X) ×ˢ Icc 2 L := by
    intro pr hpr
    obtain ⟨hp, hr2, hrL, hpX⟩ := (mem_boundedPrimePowerPairs P L X pr.1 pr.2).mp hpr
    have hsq : pr.1^2 ≤ X := (Nat.pow_le_pow_right (hprime pr.1 hp).pos hr2).trans hpX
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨(hprime pr.1 hp).pos, Nat.le_sqrt'.mpr hsq⟩,
      mem_Icc.mpr ⟨hr2, hrL⟩⟩
  calc
    _ ≤ (Ioc 0 (Nat.sqrt X) ×ˢ Icc 2 L).card := card_le_card hsub
    _ = Nat.sqrt X * (Icc 2 L).card := by simp only [card_product, Nat.card_Ioc, Nat.sub_zero]
    _ ≤ Nat.sqrt X * L := Nat.mul_le_mul_left _ (by rw [Nat.card_Icc]; omega)

/-- Finite exact density sum plus the actual number of possible errors. -/
theorem ap_actualExcessExpectation_le {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    (apSample N Q a hQ hN).actualExcessExpectation (fun n => n+offset) P ≤
      (∑ pr ∈ boundedPrimePowerPairs P (Nat.log 2 X) X, 1/(pr.1^pr.2 : ℝ))+
      2*(Nat.sqrt X : ℝ)*(Nat.log 2 X : ℝ)/(apClass N Q a).card := by
  let S := apSample N Q a hQ hN
  have hn : ∀ n ∈ S.s, n+offset ≠ 0 := by
    intro n hn
    change n ∈ apClass N Q a at hn
    have hni := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hb : ∀ n ∈ S.s, n+offset ≤ X := hX
  rw [S.actualExcessExpectation_eq_boundedPrimePower_sum (fun n => n+offset) P X hprime hn hb]
  have hsum := sum_le_sum (s := boundedPrimePowerPairs P (Nat.log 2 X) X)
    (fun pr hpr => apSample_arithmeticDivisibilityMass_le_of_coprime hQ hN
      (pow_pos (hprime pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pos _)
      ((hcop pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pow_right pr.2) a offset)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hcard : ((boundedPrimePowerPairs P (Nat.log 2 X) X).card : ℝ) ≤
      (Nat.sqrt X : ℝ)*(Nat.log 2 X : ℝ) := by
    exact_mod_cast boundedPrimePowerPairs_card_le P (Nat.log 2 X) X hprime
  have hc : (0 : ℝ) ≤ 2/(apClass N Q a).card := by positivity
  have he := mul_le_mul_of_nonneg_right hcard hc
  have hr : (Nat.sqrt X : ℝ)*(Nat.log 2 X : ℝ)*(2/(apClass N Q a).card) =
      2*(Nat.sqrt X : ℝ)*(Nat.log 2 X : ℝ)/(apClass N Q a).card := by ring
  exact hsum.trans (add_le_add le_rfl (he.trans_eq hr))

theorem ap_actualAffineDyadicExcessExpectation_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset : ℕ) (hoffset : offset ≤ N)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime Q p) :
    (apSample N Q a hQ hN).actualExcessExpectation (fun n => n+offset) P ≤
      (∑ pr ∈ boundedPrimePowerPairs P (Nat.log 2 (3*N)) (3*N), 1/(pr.1^pr.2 : ℝ))+
      2*(Nat.sqrt (3*N) : ℝ)*(Nat.log 2 (3*N) : ℝ)/(apClass N Q a).card := by
  apply ap_actualExcessExpectation_le hQ hN a offset (3*N) P hprime hcop
  intro n hn
  have hi := mem_Ioc.mp (mem_filter.mp hn).1
  omega

/-- Two distinct primes larger than sqrt(X) cannot both divide a
positive integer at most X. -/
theorem large_prime_divisors_card_le_one (P : Finset ℕ) {n X : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hn : n ≠ 0) (hX : n ≤ X)
    (hlarge : ∀ p ∈ P, Nat.sqrt X < p) :
    (P.filter fun p => p ∣ n).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
  obtain ⟨hqP, hqn⟩ := mem_filter.mp hq
  by_contra hne
  have hcop := (Nat.coprime_primes (hprime p hpP) (hprime q hqP)).mpr hne
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  have hlo := Nat.mul_le_mul (Nat.succ_le_iff.mpr (hlarge p hpP))
    (Nat.succ_le_iff.mpr (hlarge q hqP))
  have hroot := Nat.lt_succ_sqrt X
  omega

namespace Sample

variable {Ω : Type*} (S : Sample Ω)

theorem sum_arithmeticDivisibilityMass_le_one_large
    (f : Ω → ℕ) (P : Finset ℕ) (X : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hn : ∀ ω ∈ S.s, f ω ≠ 0)
    (hX : ∀ ω ∈ S.s, f ω ≤ X) (hlarge : ∀ p ∈ P, Nat.sqrt X < p) :
    (∑ p ∈ P, S.arithmeticDivisibilityMass f p) ≤ 1 := by
  have hpoint : ∀ ω ∈ S.s, (∑ p ∈ P, if p ∣ f ω then (1 : ℝ) else 0) ≤ 1 := by
    intro ω hω
    have hc := large_prime_divisors_card_le_one P hprime (hn ω hω) (hX ω hω) hlarge
    have hcR : ((P.filter fun p => p ∣ f ω).card : ℝ) ≤ 1 := by exact_mod_cast hc
    simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcR
  calc
    _ = S.expectation (fun ω => ∑ p ∈ P, if p ∣ f ω then (1 : ℝ) else 0) := by
      rw [S.expectation_finset_sum_exact]
      exact sum_congr rfl fun p _ => S.arithmeticDivisibilityMass_eq_indicator f p
    _ ≤ S.expectation (fun _ => 1) := by
      unfold expectation
      exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpoint ω hω) (S.w_nonneg ω hω)
    _ = 1 := S.expectation_const 1

end Sample

/-- The actual outside-prime count costs only sqrt(X) interval errors;
all larger primes together cost at most one. -/
theorem ap_actualOutsideExpectation_le {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (P inside : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p ∉ inside → Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    (apSample N Q a hQ hN).expectation (fun n =>
      ((generalGCoefficientRecord P inside (n+offset).factorization).outsideCount : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∉ inside ∧ p ≤ Nat.sqrt X), 1/(p : ℝ))+
      2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1 := by
  let S := apSample N Q a hQ hN
  let U := P.filter fun p => p ∉ inside
  let V := U.filter fun p => p ≤ Nat.sqrt X
  let T := U.filter fun p => ¬p ≤ Nat.sqrt X
  have hn : ∀ n ∈ S.s, n+offset ≠ 0 := by
    intro n hn
    change n ∈ apClass N Q a at hn
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hbig := S.sum_arithmeticDivisibilityMass_le_one_large (fun n => n+offset) T X
    (fun p hp => hprime p (mem_filter.mp (mem_filter.mp hp).1).1) hn hX
    (fun p hp => by have h := (mem_filter.mp hp).2; omega)
  have hsmall := sum_le_sum (s := V) (fun p hp =>
    apSample_arithmeticDivisibilityMass_le_of_coprime hQ hN
      (hprime p (mem_filter.mp (mem_filter.mp hp).1).1).pos
      (hcop p (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp (mem_filter.mp hp).1).2)
      a offset)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsmall
  have hcard : V.card ≤ Nat.sqrt X := by
    have hsub : V ⊆ Ioc 0 (Nat.sqrt X) := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hprime p (mem_filter.mp (mem_filter.mp hp).1).1).pos,
        (mem_filter.mp hp).2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  have hcardR : (V.card : ℝ) ≤ Nat.sqrt X := by exact_mod_cast hcard
  have herr := mul_le_mul_of_nonneg_right hcardR
    (show (0 : ℝ) ≤ 2/(apClass N Q a).card by positivity)
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ Nat.sqrt X)
    (fun p => S.arithmeticDivisibilityMass (fun n => n+offset) p)
  rw [S.actualGeneralGOutsideCount_expectation_eq_divisibility_sum
    (fun n => n+offset) P inside hprime hn, ← hsplit]
  have hV : V = P.filter (fun p => p ∉ inside ∧ p ≤ Nat.sqrt X) := by
    ext p
    simp only [V, U, mem_filter, and_assoc]
  change (∑ p ∈ V, S.arithmeticDivisibilityMass (fun n => n+offset) p)+
    (∑ p ∈ T, S.arithmeticDivisibilityMass (fun n => n+offset) p) ≤ _
  have hv : (V.card : ℝ)*(2/(apClass N Q a).card) ≤
      2*(Nat.sqrt X : ℝ)/(apClass N Q a).card := by
    calc
      _ ≤ (Nat.sqrt X : ℝ)*(2/(apClass N Q a).card) := herr
      _ = _ := by ring
  have hs := add_le_add (hsmall.trans (add_le_add le_rfl hv)) hbig
  simpa only [hV, S] using hs

theorem ap_actualAffineDyadicOutsideExpectation_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset : ℕ) (hoffset : offset ≤ N)
    (P inside : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p ∉ inside → Nat.Coprime Q p) :
    (apSample N Q a hQ hN).expectation (fun n =>
      ((generalGCoefficientRecord P inside (n+offset).factorization).outsideCount : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∉ inside ∧ p ≤ Nat.sqrt (3*N)), 1/(p : ℝ))+
      2*(Nat.sqrt (3*N) : ℝ)/(apClass N Q a).card+1 := by
  apply ap_actualOutsideExpectation_le hQ hN a offset (3*N) P inside hprime hcop
  intro n hn
  have hi := mem_Ioc.mp (mem_filter.mp hn).1
  omega

end
end LambertDigits.Digits.Foundation.EntropyTransfer

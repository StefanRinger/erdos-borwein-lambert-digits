import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APDivisibility

/-!
# Actual AP second moment of a finite shifted prime count

The prime-pair terms use the literal product-divisibility events and
their exact CRT density.  The displayed boundary term counts all pairs
and is uniform in the residue and in the shift.  No independence of
the actual arithmetic indicators is assumed.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def affinePrimeCount (P : Finset ℕ) (offset n : ℕ) : ℕ :=
  (P.filter fun p => p ∣ n+offset).card

theorem affinePrimeCount_cast (P : Finset ℕ) (offset n : ℕ) :
    (affinePrimeCount P offset n : ℝ) =
      ∑ p ∈ P, if p ∣ n+offset then (1 : ℝ) else 0 := by
  simp only [affinePrimeCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem prime_indicator_pair_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (n : ℕ) :
    (if p ∣ n then (1 : ℝ) else 0)*(if q ∣ n then 1 else 0) =
      if p*q ∣ n then 1 else 0 := by
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [hiff,h₁,h₂]

theorem ap_prime_indicator_pair_expectation_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hQp : Q.Coprime p) (hQq : Q.Coprime q) :
    (apSample N Q a hQ hN).expectation
      (fun n => (if p ∣ n+offset then (1 : ℝ) else 0)*(if q ∣ n+offset then 1 else 0)) ≤
      (if p=q then 1/(p : ℝ) else 0)+1/((p*q : ℕ) : ℝ)+2/(apClass N Q a).card := by
  let S := apSample N Q a hQ hN
  by_cases hpq : p=q
  · subst q
    have he : S.expectation
        (fun n => (if p ∣ n+offset then (1 : ℝ) else 0)*(if p ∣ n+offset then 1 else 0)) =
        S.arithmeticDivisibilityMass (fun n => n+offset) p := by
      rw [Sample.arithmeticDivisibilityMass_eq_indicator]
      unfold Sample.expectation
      apply sum_congr rfl
      intro n _hn
      dsimp only
      split_ifs <;> simp
    rw [he,if_pos rfl]
    have hh := apSample_arithmeticDivisibilityMass_le_of_coprime hQ hN hp.pos hQp a offset
    linarith [show (0 : ℝ) ≤ 1/((p*p : ℕ) : ℝ) by positivity]
  · simp_rw [prime_indicator_pair_eq hp hq hpq]
    rw [← Sample.arithmeticDivisibilityMass_eq_indicator,if_neg hpq,zero_add]
    exact apSample_arithmeticDivisibilityMass_le_of_coprime hQ hN (mul_pos hp.pos hq.pos)
      (Nat.Coprime.mul_right hQp hQq) a offset

theorem ap_affinePrimeCount_secondMoment_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p) :
    (apSample N Q a hQ hN).expectation (fun n => (affinePrimeCount P offset n : ℝ)^2) ≤
      (∑ p ∈ P,1/(p : ℝ))+(∑ p ∈ P,1/(p : ℝ))^2+
        2*(P.card : ℝ)^2/(apClass N Q a).card := by
  let S := apSample N Q a hQ hN
  have hpoint (n : ℕ) : (affinePrimeCount P offset n : ℝ)^2 =
      ∑ p ∈ P, ∑ q ∈ P,
        (if p ∣ n+offset then (1 : ℝ) else 0)*(if q ∣ n+offset then 1 else 0) := by
    rw [affinePrimeCount_cast,pow_two,sum_mul_sum]
  have he : S.expectation (fun n => (affinePrimeCount P offset n : ℝ)^2) =
      ∑ p ∈ P, ∑ q ∈ P, S.expectation (fun n =>
        (if p ∣ n+offset then (1 : ℝ) else 0)*(if q ∣ n+offset then 1 else 0)) := by
    simp_rw [hpoint]
    rw [Sample.expectation_finset_sum_exact]
    apply sum_congr rfl
    intro p _hp
    rw [Sample.expectation_finset_sum_exact]
  have hd : (∑ p ∈ P, ∑ q ∈ P, if p=q then 1/(p : ℝ) else 0) = ∑ p ∈ P,1/(p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    simp [eq_comm,hp]
  have hr : (∑ p ∈ P, ∑ q ∈ P, 1/((p*q : ℕ) : ℝ)) = (∑ p ∈ P,1/(p : ℝ))^2 := by
    rw [pow_two,sum_mul_sum]
    simp only [Nat.cast_mul,one_div,mul_inv]
  have hb : (∑ p ∈ P, ∑ q ∈ P,
      ((if p=q then 1/(p : ℝ) else 0)+1/((p*q : ℕ) : ℝ)+2/(apClass N Q a).card)) =
      (∑ p ∈ P,1/(p : ℝ))+(∑ p ∈ P,1/(p : ℝ))^2+
        2*(P.card : ℝ)^2/(apClass N Q a).card := by
    simp_rw [sum_add_distrib]
    rw [hd,hr]
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [he]
  apply le_trans _ hb.le
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  exact ap_prime_indicator_pair_expectation_le hQ hN a offset
    (hprime p hp) (hprime q hq) (hcop p hp) (hcop q hq)

theorem Sample.nat_secondMoment_tail_le {Ω : Type*} (S : Sample Ω)
    (X : Ω → ℕ) {r : ℝ} (hr : 0 < r) :
    S.expectation (fun ω => if r < (X ω : ℝ) then 1 else 0) ≤
      S.expectation (fun ω => (X ω : ℝ)^2)/r^2 := by
  have hpoint (ω : Ω) :
      r^2*(if r < (X ω : ℝ) then (1 : ℝ) else 0) ≤ (X ω : ℝ)^2 := by
    split_ifs with h
    · simp only [mul_one]
      exact pow_le_pow_left₀ hr.le h.le 2
    · simp only [mul_zero]
      positivity
  have hs := sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpoint ω) (S.w_nonneg ω hω)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [Sample.expectation,mul_sum,sum_mul,mul_assoc,mul_left_comm,mul_comm] using hs

theorem ap_affinePrimeCount_tail_le_secondMoment {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p)
    {r : ℝ} (hr : 0 < r) :
    (apSample N Q a hQ hN).expectation
      (fun n => if r < (affinePrimeCount P offset n : ℝ) then 1 else 0) ≤
      ((∑ p ∈ P,1/(p : ℝ))+(∑ p ∈ P,1/(p : ℝ))^2+
        2*(P.card : ℝ)^2/(apClass N Q a).card)/r^2 :=
  ((apSample N Q a hQ hN).nat_secondMoment_tail_le _ hr).trans
    (div_le_div_of_nonneg_right (ap_affinePrimeCount_secondMoment_le hQ hN a offset P hprime hcop)
      (sq_nonneg r))

end
end LambertDigits.Digits.Foundation.EntropyTransfer

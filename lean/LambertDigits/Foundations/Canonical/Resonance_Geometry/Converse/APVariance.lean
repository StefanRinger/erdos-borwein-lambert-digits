import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APPrimeCountSecondMoment
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APMoments

/-!
# Centered second moments of actual arithmetic prime counts

The actual AP indicators are not independent. Their first-moment error
and the already proved prime-pair CRT count give the centered moment.
The center is the reciprocal-prime sum and is independent of residue
and shift.
-/

namespace LambertDigits.Resonance.Geometry.Converse.APVariance

open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

theorem ap_divisibility_mass_error {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (hq : 0 < q) (hcop : Q.Coprime q)
    (s t : ℕ) :
    |(apSample N Q s hQ hN).arithmeticDivisibilityMass (fun n => n+t) q - 1/(q : ℝ)| ≤
      2/(apClass N Q s).card := by
  have hc : (0 : ℝ) < (apClass N Q s).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  have he := ap_divisibility_count_error_compatible (N := N) hQ hq s t
    (show Nat.gcd Q q ∣ s+t by rw [hcop.gcd_eq_one]; exact one_dvd _)
  simp only [hcop.gcd_eq_one, Nat.cast_one] at he
  rw [apSample_arithmeticDivisibilityMass_eq_count]
  have hid : (((apClass N Q s).filter (fun n => q ∣ n+t)).card : ℝ)/(apClass N Q s).card - 1/(q : ℝ) =
      ((((apClass N Q s).filter (fun n => q ∣ n+t)).card : ℝ) -
        ((apClass N Q s).card : ℝ)*(1/(q : ℝ)))/(apClass N Q s).card := by
    field_simp
  rw [hid, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right he hc.le

def reciprocalMean (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p : ℝ)

theorem reciprocalMean_nonneg (P : Finset ℕ) : 0 ≤ reciprocalMean P := by
  unfold reciprocalMean
  positivity

theorem reciprocalMean_le_card (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) :
    reciprocalMean P ≤ (P.card : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact (div_le_one (by exact_mod_cast (hprime p hp).pos : (0 : ℝ) < p)).mpr
        (by exact_mod_cast (hprime p hp).one_le)
    _ = _ := by simp

theorem ap_prime_count_expectation (N Q s t : ℕ) (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (P : Finset ℕ) :
    (apSample N Q s hQ hN).expectation (fun n => (affinePrimeCount P t n : ℝ)) =
      ∑ p ∈ P, (apSample N Q s hQ hN).arithmeticDivisibilityMass (fun n => n+t) p := by
  simp_rw [affinePrimeCount_cast]
  rw [Sample.expectation_finset_sum_exact]
  exact sum_congr rfl (fun p _ => (Sample.arithmeticDivisibilityMass_eq_indicator _ _ _).symm)

theorem ap_prime_count_mean_error {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (s t : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p) :
    |(apSample N Q s hQ hN).expectation (fun n => (affinePrimeCount P t n : ℝ)) - reciprocalMean P| ≤
      2*(P.card : ℝ)/(apClass N Q s).card := by
  rw [ap_prime_count_expectation, reciprocalMean, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |(apSample N Q s hQ hN).arithmeticDivisibilityMass (fun n => n+t) p - 1/(p : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (2 : ℝ)/(apClass N Q s).card :=
      sum_le_sum (fun p hp => ap_divisibility_mass_error hQ hN (hprime p hp).pos (hcop p hp) s t)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem expectation_centered_square {Ω : Type*} (S : Sample Ω) (X : Ω → ℝ) (m : ℝ) :
    S.expectation (fun x => (X x-m)^2) =
      S.expectation (fun x => X x^2) - 2*m*S.expectation X + m^2 := by
  unfold Sample.expectation
  calc
    _ = ∑ x ∈ S.s, (S.w x * X x^2 - 2*m*(S.w x * X x) + S.w x*m^2) := by
      apply sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, S.sum_w]
      ring

/-- A genuinely centered second moment, not an assumed variance bound. -/
theorem ap_prime_count_centered_secondMoment_le {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (s t : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p) :
    (apSample N Q s hQ hN).expectation
      (fun n => ((affinePrimeCount P t n : ℝ)-reciprocalMean P)^2) ≤
      reciprocalMean P + 6*(P.card : ℝ)^2/(apClass N Q s).card := by
  rw [expectation_centered_square]
  have hsecond := ap_affinePrimeCount_secondMoment_le hQ hN s t P hprime hcop
  change (apSample N Q s hQ hN).expectation (fun n => (affinePrimeCount P t n : ℝ)^2) ≤
    reciprocalMean P + (reciprocalMean P)^2 + 2*(P.card : ℝ)^2/(apClass N Q s).card at hsecond
  have hmean := (abs_le.mp (ap_prime_count_mean_error hQ hN s t P hprime hcop)).1
  have hm0 := reciprocalMean_nonneg P
  have hmc := reciprocalMean_le_card P hprime
  have hJ : (0 : ℝ) < (apClass N Q s).card := by exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  have hsmall : reciprocalMean P * (P.card : ℝ) ≤ (P.card : ℝ)^2 := by nlinarith
  have hmc' := div_le_div_of_nonneg_right hsmall hJ.le
  have hcross : 2 * reciprocalMean P *
      (reciprocalMean P - (apSample N Q s hQ hN).expectation
        (fun n => (affinePrimeCount P t n : ℝ))) ≤ 4*(P.card : ℝ)^2/(apClass N Q s).card := by
    calc
      _ ≤ 2 * reciprocalMean P * (2*(P.card : ℝ)/(apClass N Q s).card) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4*(reciprocalMean P*(P.card : ℝ)/(apClass N Q s).card) := by ring
      _ ≤ 4*((P.card : ℝ)^2/(apClass N Q s).card) :=
        mul_le_mul_of_nonneg_left hmc' (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (reciprocalMean P + (reciprocalMean P)^2 + 2*(P.card : ℝ)^2/(apClass N Q s).card) -
        2*reciprocalMean P*(apSample N Q s hQ hN).expectation (fun n => (affinePrimeCount P t n : ℝ)) +
        (reciprocalMean P)^2 := by linarith only [hsecond]
    _ = reciprocalMean P + 2*(P.card : ℝ)^2/(apClass N Q s).card +
        2*reciprocalMean P*(reciprocalMean P -
          (apSample N Q s hQ hN).expectation (fun n => (affinePrimeCount P t n : ℝ))) := by ring
    _ ≤ reciprocalMean P + 2*(P.card : ℝ)^2/(apClass N Q s).card +
        4*(P.card : ℝ)^2/(apClass N Q s).card := add_le_add le_rfl hcross
    _ = _ := by ring

theorem ap_prime_count_centered_secondMoment_le_uniform {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (s t : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p) :
    (apSample N Q s hQ hN).expectation
      (fun n => ((affinePrimeCount P t n : ℝ)-reciprocalMean P)^2) ≤
      reciprocalMean P + 12*(Q : ℝ)*(P.card : ℝ)^2/N := by
  have he := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show 0 ≤ 6*(P.card : ℝ)^2 by positivity)
  apply (ap_prime_count_centered_secondMoment_le hQ hN s t P hprime hcop).trans
  exact add_le_add le_rfl (by convert he using 1 <;> ring)

theorem real_centered_tail_le {Ω : Type*} (S : Sample Ω) (X : Ω → ℝ)
    (m : ℝ) {r : ℝ} (hr : 0 < r) :
    S.expectation (fun x => if r < |X x-m| then 1 else 0) ≤
      S.expectation (fun x => (X x-m)^2)/r^2 := by
  have hpoint (x : Ω) : r^2*(if r < |X x-m| then (1 : ℝ) else 0) ≤ (X x-m)^2 := by
    split_ifs with h
    · rw [mul_one]
      have hh := pow_le_pow_left₀ hr.le h.le 2
      simpa only [sq_abs] using hh
    · simp only [mul_zero]
      positivity
  have hs := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpoint x) (S.w_nonneg x hx)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [Sample.expectation, mul_sum, sum_mul, mul_assoc, mul_left_comm, mul_comm] using hs

#print axioms ap_prime_count_mean_error
#print axioms ap_prime_count_centered_secondMoment_le_uniform
#print axioms real_centered_tail_le

end
end LambertDigits.Resonance.Geometry.Converse.APVariance

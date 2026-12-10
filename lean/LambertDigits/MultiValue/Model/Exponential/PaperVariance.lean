import LambertDigits.MultiValue.Model.Exponential.APWindowMoments
import LambertDigits.Normality.Divergence.Exponential.PaperVariance

/-! # Actual outside-count variance for each prime class

each component is centered at its own
truncated prime reciprocal mean. No positive density of the class
is used. The tail beyond the cube-root cutoff has at most three
prime factors, exactly as in the one-value argument.
-/
namespace LambertDigits.MultiValue.Model.Exponential.PaperVariance
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence.Exponential.APMoments LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
  (large_prime_factors_card_le_three roundedCenter roundedCenter_error
   centered_square_from_truncation)
open scoped Classical Topology
noncomputable section
variable {rank : ℕ} {a : Fin rank → ℕ}

def truncatedOutsidePrimes (d : MultiValueData a) (b : Fin rank) (D : ℕ) (P : Fin rank → Finset ℕ) (C : ℕ) : Finset ℕ :=
  (boundedLargePrimes D C).filter fun p => p ∈ d.P b ∧ p ∉ P b

/-- the true class count has the AP variance bound.
-/
theorem mem_truncatedOutsidePrimes (d : MultiValueData a) (b : Fin rank) (D : ℕ) (P : Fin rank → Finset ℕ) (C p : ℕ) :
    p ∈ truncatedOutsidePrimes d b D P C ↔ p.Prime ∧ D<p ∧ p≤C ∧ p∈d.P b ∧ p∉P b := by
  simp only [truncatedOutsidePrimes, mem_filter, mem_boundedLargePrimes]
  tauto

/-- the true class count has the AP variance bound.
-/
theorem actual_count_truncation (d : MultiValueData a) (b : Fin rank) (D : ℕ) (P : Fin rank → Finset ℕ) (C n : ℕ)
    (hn : 0<n) (hsize : n < (C+1)^4) :
    affinePrimeCount (truncatedOutsidePrimes d b D P C) 0 n ≤
      (paperOutsideClassPrimes d D P b n).card ∧
    (paperOutsideClassPrimes d D P b n).card ≤
      affinePrimeCount (truncatedOutsidePrimes d b D P C) 0 n + 3 := by
  have hsmall : (paperOutsideClassPrimes d D P b n).filter (fun p => p≤C) =
      (truncatedOutsidePrimes d b D P C).filter (fun p => p∣n) := by
    ext p
    simp only [paperOutsideClassPrimes, paperLargePrimes, Nat.support_factorization,
      mem_filter, Nat.mem_primeFactors_of_ne_zero hn.ne', mem_truncatedOutsidePrimes]
    tauto
  have hlarge : (paperOutsideClassPrimes d D P b n).filter (fun p => ¬p≤C) ⊆
      n.primeFactors.filter (fun p => C<p) := by
    intro p hp
    obtain ⟨hp, hC⟩ := mem_filter.mp hp
    have hpL := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨by simpa only [Nat.support_factorization] using (mem_filter.mp hpL).1,
      lt_of_not_ge hC⟩
  have hcard := card_filter_add_card_filter_not (s := paperOutsideClassPrimes d D P b n) (fun p => p≤C)
  rw [hsmall] at hcard
  have hb := (card_le_card hlarge).trans (large_prime_factors_card_le_three hn hsize)
  simp only [affinePrimeCount, add_zero]
  omega

def outsideMean (d : MultiValueData a) (b : Fin rank) (D : ℕ) (P : Fin rank → Finset ℕ) (C : ℕ) : ℝ :=
  reciprocalMean (truncatedOutsidePrimes d b D P C)

/-- the true class count has the AP variance bound.
-/
theorem ap_actual_outside_centered_secondMoment_le {N Q D C : ℕ}
    (d : MultiValueData a) (b : Fin rank) (P : Fin rank → Finset ℕ) (hQ : 0<Q) (hN : 2*Q≤N)
    (hmod : ∀p∈Q.factorization.support, p≤D) (s t : ℕ)
    (hsize : ∀n∈apClass N Q s, n+t < (C+1)^4) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperOutsideClassPrimes d D P b (n+t)).card -
        (roundedCenter (outsideMean d b D P C) : ℝ))^2) ≤
      2*outsideMean d b D P C + 24*(Q : ℝ)*(truncatedOutsidePrimes d b D P C).card^2/N + 25 := by
  let U := truncatedOutsidePrimes d b D P C
  have hprime : ∀p∈U, p.Prime := fun p hp => (mem_truncatedOutsidePrimes d b D P C p |>.mp hp).1
  have hcop : ∀p∈U, Q.Coprime p := fun p hp => large_prime_coprime_modulus hQ hmod
    (hprime p hp) (mem_truncatedOutsidePrimes d b D P C p |>.mp hp).2.1
  have hm := ap_prime_count_centered_secondMoment_le_uniform hQ hN s t U hprime hcop
  have hpoint (n : ℕ) (hn : n∈apClass N Q s) :
      ((paperOutsideClassPrimes d D P b (n+t)).card -
        (roundedCenter (outsideMean d b D P C) : ℝ))^2 ≤
      2*((affinePrimeCount U t n : ℝ)-outsideMean d b D P C)^2+25 := by
    have hn0 : 0 < n+t := by
      have hnN := (mem_Ioc.mp ((mem_filter.mp hn).1)).1
      omega
    have htr := actual_count_truncation d b D P C (n+t) hn0 (hsize n hn)
    simp only [affinePrimeCount, add_zero] at htr
    apply centered_square_from_truncation
    · exact_mod_cast htr.1
    · exact_mod_cast htr.2
    · exact roundedCenter_error _
  have he := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n hn)
    ((apSample N Q s hQ hN).w_nonneg n hn))
  have hsum : (apSample N Q s hQ hN).expectation (fun n =>
      2*((affinePrimeCount U t n : ℝ)-outsideMean d b D P C)^2+25) =
      2*(apSample N Q s hQ hN).expectation (fun n =>
        ((affinePrimeCount U t n : ℝ)-outsideMean d b D P C)^2)+25 := by
    unfold Sample.expectation
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, (apSample N Q s hQ hN).sum_w]
    simp only [one_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  change (apSample N Q s hQ hN).expectation _ ≤ (apSample N Q s hQ hN).expectation _ at he
  rw [hsum] at he
  calc
    _ ≤ 2*(outsideMean d b D P C + 12*(Q : ℝ)*(U.card : ℝ)^2/N)+25 := by
      change (apSample N Q s hQ hN).expectation (fun n => ((affinePrimeCount U t n : ℝ)-outsideMean d b D P C)^2) ≤ outsideMean d b D P C + 12*(Q : ℝ)*(U.card : ℝ)^2/N at hm
      linarith only [he, hm]
    _ = _ := by dsimp only [U]; ring

end
end LambertDigits.MultiValue.Model.Exponential.PaperVariance

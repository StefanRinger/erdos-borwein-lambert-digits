import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APVariance
import LambertDigits.Normality.Divergence.Exponential.APMoments

/-!
# The actual outside count, with a common deterministic center

The truncation is at N^(1/3). At every actual read at most three distinct
prime divisors exceed this cutoff. Thus an actual centered second moment
follows from prime-pair CRT counting, without any independence premise.
-/
namespace LambertDigits.Normality.Divergence.Exponential.PaperVariance

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical Topology
noncomputable section

variable {a : ℕ}

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem large_prime_factors_card_le_three {n C : ℕ}
    (hn : 0 < n) (hsize : n < (C+1)^4) :
    (n.primeFactors.filter (fun p => C < p)).card ≤ 3 := by
  by_contra hh
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (show 4 ≤ (n.primeFactors.filter (fun p => C<p)).card by omega)
  have hsub : U ⊆ n.primeFactors := hU.trans (filter_subset _ _)
  have hprod : ∏ p ∈ U, p ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans (Nat.prod_primeFactors_dvd n)
  have hlow : (C+1)^4 ≤ ∏ p ∈ U, p := by
    calc
      _ = ∏ _p ∈ U, (C+1) := by simp [hcard]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => by
        have := (mem_filter.mp (hU hp)).2
        omega)
  exact (not_le_of_gt hsize) (hlow.trans (Nat.le_of_dvd hn hprod))

def truncatedOutsidePrimes (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ) (C : ℕ) : Finset ℕ :=
  (boundedActivePrimes d D C).filter fun p => p ∉ P

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem mem_truncatedOutsidePrimes (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ) (C p : ℕ) :
    p ∈ truncatedOutsidePrimes d D P C ↔ p.Prime ∧ D<p ∧ p≤C ∧ p∈d.P₀ ∧ p∉P := by
  simp only [truncatedOutsidePrimes, boundedActivePrimes, mem_filter, mem_boundedLargePrimes]
  tauto

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem actual_count_truncation (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ) (C n : ℕ)
    (hn : 0<n) (hsize : n < (C+1)^4) :
    affinePrimeCount (truncatedOutsidePrimes d D P C) 0 n ≤
      (paperOutsideActivePrimes d D P n).card ∧
    (paperOutsideActivePrimes d D P n).card ≤
      affinePrimeCount (truncatedOutsidePrimes d D P C) 0 n + 3 := by
  have hsmall : (paperOutsideActivePrimes d D P n).filter (fun p => p≤C) =
      (truncatedOutsidePrimes d D P C).filter (fun p => p∣n) := by
    ext p
    simp only [paperOutsideActivePrimes, paperLargePrimes, Nat.support_factorization,
      mem_filter, Nat.mem_primeFactors_of_ne_zero hn.ne', mem_truncatedOutsidePrimes]
    tauto
  have hlarge : (paperOutsideActivePrimes d D P n).filter (fun p => ¬p≤C) ⊆
      n.primeFactors.filter (fun p => C<p) := by
    intro p hp
    obtain ⟨hp, hC⟩ := mem_filter.mp hp
    have hpL := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨by simpa only [Nat.support_factorization] using (mem_filter.mp hpL).1,
      lt_of_not_ge hC⟩
  have hcard := card_filter_add_card_filter_not (s := paperOutsideActivePrimes d D P n) (fun p => p≤C)
  rw [hsmall] at hcard
  have hb := (card_le_card hlarge).trans (large_prime_factors_card_le_three hn hsize)
  simp only [affinePrimeCount, add_zero]
  omega

def outsideMean (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ) (C : ℕ) : ℝ :=
  reciprocalMean (truncatedOutsidePrimes d D P C)

def roundedCenter (x : ℝ) : ℤ := ⌊x + 1/2⌋

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem roundedCenter_error (x : ℝ) : |x-(roundedCenter x : ℝ)| ≤ 1/2 := by
  have hlo := Int.floor_le (x+1/2)
  have hhi := Int.lt_floor_add_one (x+1/2)
  change |x-(⌊x+1/2⌋ : ℤ)| ≤ 1/2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem centered_square_from_truncation {v A σ b : ℝ}
    (hA : A≤v) (hv : v≤A+3) (hb : |σ-b|≤1/2) :
    (v-b)^2 ≤ 2*(A-σ)^2+25 := by
  have hbl := (abs_le.mp hb).1
  have hbu := (abs_le.mp hb).2
  have hd : |(v-A)+(σ-b)| ≤ 7/2 := by
    rw [abs_le]
    constructor <;> linarith
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  simp only [sq_abs] at hd2
  nlinarith [sq_nonneg ((A-σ)-((v-A)+(σ-b)))]

/-- Paper: lem:var (Lemma F.2), the literal omitted-prime second-moment proof. -/
theorem ap_actual_outside_centered_secondMoment_le {N Q D C : ℕ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0<Q) (hN : 2*Q≤N)
    (hmod : ∀p∈Q.factorization.support, p≤D) (s t : ℕ)
    (hsize : ∀n∈apClass N Q s, n+t < (C+1)^4) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperOutsideActivePrimes d D P (n+t)).card -
        (roundedCenter (outsideMean d D P C) : ℝ))^2) ≤
      2*outsideMean d D P C + 24*(Q : ℝ)*(truncatedOutsidePrimes d D P C).card^2/N + 25 := by
  let U := truncatedOutsidePrimes d D P C
  have hprime : ∀p∈U, p.Prime := fun p hp => (mem_truncatedOutsidePrimes d D P C p |>.mp hp).1
  have hcop : ∀p∈U, Q.Coprime p := fun p hp => large_prime_coprime_modulus hQ hmod
    (hprime p hp) (mem_truncatedOutsidePrimes d D P C p |>.mp hp).2.1
  have hm := ap_prime_count_centered_secondMoment_le_uniform hQ hN s t U hprime hcop
  have hpoint (n : ℕ) (hn : n∈apClass N Q s) :
      ((paperOutsideActivePrimes d D P (n+t)).card -
        (roundedCenter (outsideMean d D P C) : ℝ))^2 ≤
      2*((affinePrimeCount U t n : ℝ)-outsideMean d D P C)^2+25 := by
    have hn0 : 0 < n+t := by
      have hnN := (mem_Ioc.mp ((mem_filter.mp hn).1)).1
      omega
    have htr := actual_count_truncation d D P C (n+t) hn0 (hsize n hn)
    simp only [affinePrimeCount, add_zero] at htr
    apply centered_square_from_truncation
    · exact_mod_cast htr.1
    · exact_mod_cast htr.2
    · exact roundedCenter_error _
  have he := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n hn)
    ((apSample N Q s hQ hN).w_nonneg n hn))
  have hsum : (apSample N Q s hQ hN).expectation (fun n =>
      2*((affinePrimeCount U t n : ℝ)-outsideMean d D P C)^2+25) =
      2*(apSample N Q s hQ hN).expectation (fun n =>
        ((affinePrimeCount U t n : ℝ)-outsideMean d D P C)^2)+25 := by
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
    _ ≤ 2*(outsideMean d D P C + 12*(Q : ℝ)*(U.card : ℝ)^2/N)+25 := by
      change (apSample N Q s hQ hN).expectation (fun n => ((affinePrimeCount U t n : ℝ)-outsideMean d D P C)^2) ≤ outsideMean d D P C + 12*(Q : ℝ)*(U.card : ℝ)^2/N at hm
      linarith only [he, hm]
    _ = _ := by dsimp only [U]; ring

end
end LambertDigits.Normality.Divergence.Exponential.PaperVariance

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.large_prime_factors_card_le_three
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.large_prime_factors_card_le_three

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.mem_truncatedOutsidePrimes
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.mem_truncatedOutsidePrimes

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.actual_count_truncation
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.actual_count_truncation

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.roundedCenter_error
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.roundedCenter_error

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.centered_square_from_truncation
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.centered_square_from_truncation

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_actual_outside_centered_secondMoment_le
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_actual_outside_centered_secondMoment_le

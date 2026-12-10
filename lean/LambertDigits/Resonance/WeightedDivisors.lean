import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Definitions
import Mathlib.NumberTheory.Divisors
import LambertDigits.Resonance.Profile

/-! # Divisor sums of prime factor counts -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.WeightedLambert
open LambertDigits.Resonance.Lattice

/-- The doubled divisor coefficient avoids denominators in the digit series. -/
def coefficient (w : ℕ → ℕ) (n : ℕ) : ℤ :=
  (2 : ℤ) * ↑(∑ d ∈ n.divisors, w d)

/-- Pair a divisor with its complementary divisor. -/
theorem coefficient_cardFactors {n : ℕ} (hn : 0 < n) :
    coefficient ArithmeticFunction.cardFactors n =
      (ArithmeticFunction.cardFactors n : ℤ) * (n.divisors.card : ℤ) := by
  have hpair : (∑ d ∈ n.divisors, ArithmeticFunction.cardFactors (n / d)) =
      ∑ d ∈ n.divisors, ArithmeticFunction.cardFactors d := by
    rw [Nat.sum_div_divisors]
  have hsum : 2 * (∑ d ∈ n.divisors, ArithmeticFunction.cardFactors d) =
      ArithmeticFunction.cardFactors n * n.divisors.card := by
    calc
      _ = ∑ d ∈ n.divisors,
          (ArithmeticFunction.cardFactors (n / d) + ArithmeticFunction.cardFactors d) := by
        rw [sum_add_distrib, hpair, two_mul]
      _ = ∑ _d ∈ n.divisors, ArithmeticFunction.cardFactors n := by
        apply sum_congr rfl
        intro d hd
        have hdv := (Nat.mem_divisors.mp hd).1
        have hd0 := Nat.pos_of_dvd_of_pos hdv hn
        have hq := Nat.div_pos (Nat.le_of_dvd hn hdv) hd0
        rw [← ArithmeticFunction.cardFactors_mul hq.ne' hd0.ne', Nat.div_mul_cancel hdv]
      _ = _ := by simp [mul_comm]
  unfold coefficient
  exact_mod_cast hsum

theorem distinctCount_all : distinctCount {p : ℕ | p.Prime} = ArithmeticFunction.cardDistinctFactors := by
  funext n
  have hall (Q : Set ℕ) (hQ : ∀ p : ℕ, Nat.Prime p → p ∈ Q) :
      distinctCount Q n = n.primeFactors.card := by
    rw [distinctCount, filter_eq_self.mpr (fun p hp => hQ p (Nat.prime_of_mem_primeFactors hp))]
  rw [hall {p : ℕ | p.Prime} (fun _ hp => hp), ArithmeticFunction.cardDistinctFactors_apply]
  exact List.card_toFinset (l := n.primeFactorsList)

theorem distinctCount_le_cardFactors (Q : Set ℕ) (n : ℕ) :
    distinctCount Q n ≤ ArithmeticFunction.cardFactors n := by
  calc
    _ ≤ n.primeFactors.card := card_filter_le _ _
    _ = ArithmeticFunction.cardDistinctFactors n := by
      rw [ArithmeticFunction.cardDistinctFactors_apply]
      exact List.card_toFinset (l := n.primeFactorsList)
    _ ≤ ArithmeticFunction.cardFactors n := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
      exact (List.dedup_sublist _).length_le

theorem distinctCount_le_self (Q : Set ℕ) (n : ℕ) : distinctCount Q n ≤ n :=
  (distinctCount_le_cardFactors Q n).trans (Averages.cardFactors_le_self n)

private theorem divisorCount_of_multiple {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (h : p ∣ n) :
    (n.divisors.filter fun d => p ∣ d).card = (n / p).divisors.card := by
  have hq := Nat.div_pos (Nat.le_of_dvd hn h) hp
  have hset : n.divisors.filter (fun d => p ∣ d) =
      (n / p).divisors.image (fun d => p * d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hpd⟩ := mem_filter.mp hd
      refine mem_image.mpr ⟨d / p, Nat.mem_divisors.mpr ⟨?_, hq.ne'⟩,
        Nat.mul_div_cancel' hpd⟩
      apply (Nat.dvd_div_iff_mul_dvd h).mpr
      rw [Nat.mul_div_cancel' hpd]
      exact (Nat.mem_divisors.mp hdn).1
    · intro hd
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd h).mp (Nat.mem_divisors.mp hk).1, hn.ne'⟩, dvd_mul_right p k⟩
  rw [hset]
  exact card_image_of_injective _ (fun _ _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy)

/-- For each prime divisor in the selected set, count the divisors containing it. -/
theorem sum_distinctCount (Q : Set ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, distinctCount Q d) =
      ∑ p ∈ n.primeFactors.filter (fun p => p ∈ Q), (n / p).divisors.card := by
  let S := n.primeFactors.filter (fun p => p ∈ Q)
  have row (d : ℕ) (hd : d ∈ n.divisors) :
      distinctCount Q d = ∑ p ∈ S, if p ∣ d then 1 else 0 := by
    have he : d.primeFactors.filter (fun p => p ∈ Q) = S.filter (fun p => p ∣ d) := by
      ext p
      simp only [S, mem_filter]
      constructor
      · rintro ⟨hp, hpQ⟩
        exact ⟨⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne' hp, hpQ⟩,
          Nat.dvd_of_mem_primeFactors hp⟩
      · rintro ⟨⟨hp, hpQ⟩, hpd⟩
        exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd,
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn).ne'⟩, hpQ⟩
    rw [distinctCount, he, ← sum_filter]
    simp
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro p hp
  have hp' := (mem_filter.mp hp).1
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact divisorCount_of_multiple hn (Nat.prime_of_mem_primeFactors hp').pos
    (Nat.dvd_of_mem_primeFactors hp')

/-- Removing a single prime lowers just one exponent in the divisor product. -/
theorem divisorCount_div_prime {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    (n / p).divisors.card * (n.factorization p + 1) =
      n.divisors.card * n.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hq := Nat.div_pos (Nat.le_of_dvd hn hpn) hpr.pos
  have h1 : 1 ≤ n.factorization p := (hpr.dvd_iff_one_le_factorization hn.ne').mp hpn
  have hf (q : ℕ) : (n / p).factorization q =
      n.factorization q - (if q = p then 1 else 0) := by
    rw [Nat.factorization_div hpn, Finsupp.tsub_apply, hpr.factorization]
    simp [Finsupp.single_apply, eq_comm]
  have hs : (n / p).divisors.card = ∏ q ∈ n.primeFactors, ((n/p).factorization q + 1) := by
    rw [Nat.card_divisors hq.ne']
    apply prod_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpn) hn.ne')
    intro q _ hnot
    have hz : (n / p).factorization q = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hnot
    simp [hz]
  have hrest : (∏ q ∈ n.primeFactors.erase p, ((n / p).factorization q + 1)) =
      ∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1) := by
    apply prod_congr rfl
    intro q hq'
    simp [hf, (mem_erase.mp hq').1]
  have he : (n / p).factorization p + 1 = n.factorization p := by
    rw [hf]
    simp only [↓reduceIte]
    omega
  rw [hs, Nat.card_divisors hn.ne',
    ← mul_prod_erase n.primeFactors (fun q => (n / p).factorization q + 1) hp,
    ← mul_prod_erase n.primeFactors (fun q => n.factorization q + 1) hp, hrest, he]
  ring

/-- The doubled coefficient at a squarefree integer. -/
theorem coefficient_distinctCount_squarefree (Q : Set ℕ) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) :
    coefficient (distinctCount Q) n = (distinctCount Q n : ℤ) * (n.divisors.card : ℤ) := by
  have hsum : 2 * (∑ d ∈ n.divisors, distinctCount Q d) = distinctCount Q n * n.divisors.card := by
    rw [sum_distinctCount Q hn, mul_sum]
    calc
      _ = ∑ _p ∈ n.primeFactors.filter (fun p => p ∈ Q), n.divisors.card := by
        apply sum_congr rfl
        intro p hp
        have hp' := (mem_filter.mp hp).1
        have hv := Nat.factorization_eq_one_of_squarefree hsq
          (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp')
        simpa [hv, mul_comm] using divisorCount_div_prime hn hp'
      _ = _ := by simp [distinctCount]
  unfold coefficient
  exact_mod_cast hsum

end LambertDigits.Resonance.WeightedLambert

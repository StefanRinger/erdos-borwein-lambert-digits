import LambertDigits.Profiles.Adaptive.Definitions
import LambertDigits.Profiles.Adaptive.PrimeSubsetSecondMoment
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ArithmeticElementary
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeBandVariance

/-! # The deterministic remainder on the original integer

The small omitted primes, at most three large prime divisors, and the
repeated-prime excess are all evaluated at the same integer. This is the
remainder-moment decomposition, specialized away from
the unnecessary dilation record.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31), the exact finite prime counter.
-/
def primeDivisorCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  (P.filter (fun p => p ∣ n)).card

/-- Paper: lem:window (Lemma F.31), the actual nonnegative remainder.
-/
def primeRemainder (f : ℕ → ℕ) (P : Finset ℕ) (n : ℕ) : ℕ :=
  f n - primeDivisorCount P n

/-- Paper: lem:window (Lemma F.31), equality with the set of actual prime divisors.
-/
theorem primeDivisorCountEqInter (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (hn : n ≠ 0) :
    primeDivisorCount P n = (n.primeFactors ∩ P).card := by
  unfold primeDivisorCount
  congr 1
  ext p
  simp only [mem_filter, mem_inter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hP p hp, hdvd, hn⟩, hp⟩
  · rintro ⟨⟨_, hdvd, _⟩, hp⟩
    exact ⟨hp, hdvd⟩

/-- Paper: lem:window (Lemma F.31), the window count is below either full count.
-/
theorem primeDivisorCountLeFactorCount {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : n ≠ 0) :
    primeDivisorCount P n ≤ f n := by
  have hω : primeDivisorCount P n ≤ ArithmeticFunction.cardDistinctFactors n := by
    rw [primeDivisorCountEqInter P hP n hn, LambertDigits.Foundations.Entropy.omega_eq_prime_divisor_card]
    exact card_le_card inter_subset_left
  rcases hf with rfl | rfl
  · exact hω
  · exact hω.trans (distinctFactorsLeFactors n)

/-- Paper: lem:window (Lemma F.31), no information is lost by the natural subtraction.
-/
theorem primeCountAddRemainder {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : n ≠ 0) :
    primeDivisorCount P n + primeRemainder f P n = f n :=
  Nat.add_sub_of_le (primeDivisorCountLeFactorCount hf P hP n hn)

/-- Paper: lem:window (Lemma F.31(b)), the exact deterministic bound
R ≤ A + 3 + E on the original source.
-/
theorem primeRemainderBound {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n)
    {x : ℝ} (hx : 1 ≤ x) (hsize : (n : ℝ) < x ^ 4) :
    (primeRemainder f P n : ℝ) ≤
      primeSubsetCount (Nat.primesLE ⌊x⌋₊ \ P) (n : ℤ) + 3 + (omegaExcess n : ℝ) := by
  let Q : Finset ℕ := n.primeFactors \ P
  let Q₀ : Finset ℕ := Q.filter (fun p : ℕ => (p : ℝ) ≤ x)
  let Q₁ : Finset ℕ := Q.filter (fun p : ℕ => ¬ (p : ℝ) ≤ x)
  have hsplit : Q₀.card + Q₁.card = Q.card :=
    card_filter_add_card_filter_not (s := Q) (fun p => (p : ℝ) ≤ x)
  have hsmall : Q₀ ⊆ (Nat.primesLE ⌊x⌋₊ \ P).filter
      (fun p : ℕ => (p : ℤ) ∣ (n : ℤ)) := by
    intro p hp
    have hpQ := (mem_filter.mp hp).1
    have hpx := (mem_filter.mp hp).2
    have hpn := (mem_sdiff.mp hpQ).1
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hpd := (Nat.mem_primeFactors.mp hpn).2.1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hpQ).2⟩, ?_⟩
    · exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpx, hpp⟩
    · exact_mod_cast hpd
  have hlarge : Q₁.card ≤ 3 :=
    card_large_prime_divisors_le_three Q₁ n hn.ne' hx hsize
      (fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hp).1).1)
      (fun p hp => (Nat.mem_primeFactors.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2.1)
      (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
  have hcount : Q.card ≤
      ((Nat.primesLE ⌊x⌋₊ \ P).filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))).card + 3 := by
    have hs := card_le_card hsmall
    omega
  have hfupper : f n ≤ ArithmeticFunction.cardDistinctFactors n + omegaExcess n := by
    have hle := distinctFactorsLeFactors n
    rcases hf with rfl | rfl
    · omega
    · unfold omegaExcess
      omega
  rw [LambertDigits.Foundations.Entropy.omega_eq_prime_divisor_card] at hfupper
  have hpartition := card_inter_add_card_sdiff n.primeFactors P
  have hread := primeDivisorCountEqInter P hP n hn.ne'
  have hrest : primeRemainder f P n ≤ Q.card + omegaExcess n := by
    dsimp only [primeRemainder, Q] at *
    omega
  have htotal : primeRemainder f P n ≤
      ((Nat.primesLE ⌊x⌋₊ \ P).filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ))).card +
        3 + omegaExcess n := by omega
  rw [primeSubsetCountEqCardFilter]
  exact_mod_cast htotal

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.primeDivisorCountEqInter
#print axioms LambertDigits.Profiles.Adaptive.primeDivisorCountLeFactorCount
#print axioms LambertDigits.Profiles.Adaptive.primeCountAddRemainder
#print axioms LambertDigits.Profiles.Adaptive.primeRemainderBound

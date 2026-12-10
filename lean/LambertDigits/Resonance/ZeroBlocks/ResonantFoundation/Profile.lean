import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticSieve
import LambertDigits.Resonance.ZeroBlocks.IndependentLaws.SquareDivisors

/-!
# Arithmetic profile factorization without a maximal c-adic valuation

Small primes of valuation one contribute the prescribed power `c^r`.
All repeated small-prime factors are put into `smallRemainder`, which may
itself be divisible by c.  This choice is valid for composite c.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

def profileProduct (G : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, G (n.factorization p)

def smallSingles (n T : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≤ T ∧ n.factorization p = 1)

def smallRepeated (n T : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≤ T ∧ n.factorization p ≠ 1)

def smallRemainder (G : ℕ → ℕ) (n T : ℕ) : ℕ :=
  ∏ p ∈ smallRepeated n T, G (n.factorization p)

def smallExponent (r n T : ℕ) : ℕ := r * (smallSingles n T).card

def middleFactors (n T z : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => T < p ∧ p ≤ z)

def farFactors (n z : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => z < p)

def middleWindow (T z : ℕ) : Finset ℕ := (Ioc T z).filter Nat.Prime

def regularAbove (n T : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, T < p → n.factorization p = 1

def smallHeight (G : ℕ → ℕ) (c n T : ℕ) : ℕ :=
  Nat.clog c (max 1 (smallRemainder G n T))

theorem smallRemainder_le_height (G : ℕ → ℕ) {c : ℕ} (hc : 1 < c) (n T : ℕ) :
    smallRemainder G n T ≤ c ^ smallHeight G c n T :=
  (le_max_right _ _).trans (Nat.le_pow_clog hc _)

theorem smallHeight_zero_of_remainder_zero (G : ℕ → ℕ) (c n T : ℕ)
    (hu : smallRemainder G n T = 0) : smallHeight G c n T = 0 := by
  simp [smallHeight, hu]

theorem smallRepeated_valuation_ge_two {n T p : ℕ} (hp : p ∈ smallRepeated n T) :
    2 ≤ n.factorization p := by
  have hpQ := (mem_filter.mp hp).1
  have hpos : n.factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rwa [Nat.support_factorization]
  have hne := (mem_filter.mp hp).2.2
  omega

theorem profile_split (G : ℕ → ℕ) (c r n T z : ℕ) (hG : G 1 = c ^ r)
    (hTz : T ≤ z) (hreg : regularAbove n T) :
    profileProduct G n = smallRemainder G n T *
      c ^ (smallExponent r n T + r * (middleFactors n T z).card + r * (farFactors n z).card) := by
  let Q := n.primeFactors
  let S := Q.filter (fun p => p ≤ T)
  let L := Q.filter (fun p => ¬p ≤ T)
  have hs := prod_filter_mul_prod_filter_not S (fun p => n.factorization p = 1)
    (fun p => G (n.factorization p))
  have hl := prod_filter_mul_prod_filter_not L (fun p => p ≤ z)
    (fun p => G (n.factorization p))
  have hfull := prod_filter_mul_prod_filter_not Q (fun p => p ≤ T)
    (fun p => G (n.factorization p))
  have hS1 : S.filter (fun p => n.factorization p = 1) = smallSingles n T := by
    simp only [S, Q, filter_filter, smallSingles]
  have hS2 : S.filter (fun p => ¬n.factorization p = 1) = smallRepeated n T := by
    simp only [S, Q, filter_filter, smallRepeated]
  have hL1 : L.filter (fun p => p ≤ z) = middleFactors n T z := by
    simp only [L, Q, filter_filter, middleFactors, not_le]
  have hL2 : L.filter (fun p => ¬p ≤ z) = farFactors n z := by
    ext p
    simp only [L, Q, mem_filter, farFactors]
    constructor
    · rintro ⟨⟨hp, _⟩, hz⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, hz⟩
      exact ⟨⟨hp, by omega⟩, by omega⟩
  have hs1prod : (∏ p ∈ smallSingles n T, G (n.factorization p)) =
      (c ^ r) ^ (smallSingles n T).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2.2, hG]
  have hl1prod : (∏ p ∈ middleFactors n T z, G (n.factorization p)) =
      (c ^ r) ^ (middleFactors n T z).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    have h := mem_filter.mp hp
    rw [hreg p h.1 h.2.1, hG]
  have hl2prod : (∏ p ∈ farFactors n z, G (n.factorization p)) =
      (c ^ r) ^ (farFactors n z).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    have h := mem_filter.mp hp
    rw [hreg p h.1 (by omega), hG]
  rw [hS1, hS2, hs1prod] at hs
  rw [hL1, hL2, hl1prod, hl2prod] at hl
  change _ * _ = profileProduct G n at hfull
  rw [← hs, ← hl] at hfull
  rw [← hfull]
  simp only [smallRemainder, smallExponent, pow_add, pow_mul]
  ac_rfl

theorem middleWindow_prime {T z p : ℕ} (hp : p ∈ middleWindow T z) : Nat.Prime p :=
  (mem_filter.mp hp).2

theorem middleFactors_eq_filter {n T z : ℕ} (hn : n ≠ 0) :
    middleFactors n T z = (middleWindow T z).filter (fun p => p ∣ n) := by
  ext p
  simp only [middleFactors, middleWindow, mem_filter, mem_Ioc,
    Nat.mem_primeFactors_of_ne_zero hn]
  tauto

theorem exactCore_middle_eq {n T z : ℕ} (hn : n ≠ 0) (hreg : regularAbove n T) :
    exactCore (middleWindow T z) n = some (middleFactors n T z) := by
  apply (exactCore_eq_some_iff _ _ _).mpr
  constructor
  · intro p hp hsq
    have hpprime := middleWindow_prime hp
    have hple : 2 ≤ n.factorization p := (hpprime.pow_dvd_iff_le_factorization hn).mp hsq
    have hdiv : p ∣ n := hpprime.dvd_iff_one_le_factorization hn |>.mpr (by omega)
    have hpQ : p ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hpprime, hdiv⟩
    have hT : T < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [hreg p hpQ hT] at hple
    omega
  · exact (middleFactors_eq_filter hn).symm

theorem profile_split_exactCore {G : ℕ → ℕ} {c r n T z : ℕ} {d : Finset ℕ}
    (hn : n ≠ 0) (hG : G 1 = c ^ r) (hTz : T ≤ z) (hreg : regularAbove n T)
    (hd : exactCore (middleWindow T z) n = some d) :
    profileProduct G n = smallRemainder G n T *
      c ^ (smallExponent r n T + r * d.card + r * (farFactors n z).card) := by
  have he : d = middleFactors n T z := Option.some.inj (hd.symm.trans (exactCore_middle_eq hn hreg))
  rw [he]
  exact profile_split G c r n T z hG hTz hreg

theorem profileProduct_divisor {n : ℕ} (hn : n ≠ 0) :
    profileProduct (fun v => v + 1) n = LambertDigits.Digits.Foundation.BinaryObstruction.tau n := by
  simpa only [profileProduct, Finsupp.prod, Nat.support_factorization] using
    (LambertDigits.Digits.Foundation.BinaryObstruction.tau_eq_factorization_prod hn).symm

theorem profileProduct_constant (a n : ℕ) : profileProduct (fun _ => a) n = a ^ n.primeFactors.card := by
  simp only [profileProduct, prod_const]

end LambertDigits.Digits.Foundation.Resonant

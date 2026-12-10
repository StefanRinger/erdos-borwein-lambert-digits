import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Primes.Shifted.SmoothPart
import LambertDigits.Primes.Shifted.SieveProduct

/-! # The actual progression fibres of the shifted-prime count

All statements retain the original positive shifted indices, including
negative shifts. A fibre is indexed by the complete small-prime part.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- Positive shifted-prime indices are represented as natural numbers. -/
def shiftedIndex (s : ℤ) (p : ℕ) : ℕ := Int.toNat ((p : ℤ) + s)

theorem shiftedIndex_cast {s : ℤ} {p : ℕ} (h : 0 < (p : ℤ) + s) :
    (shiftedIndex s p : ℤ) = (p : ℤ) + s := Int.toNat_of_nonneg h.le

theorem shiftedIndex_pos {s : ℤ} {p : ℕ} (h : 0 < (p : ℤ) + s) :
    0 < shiftedIndex s p := by
  have hh := shiftedIndex_cast h
  omega

/-- The fibre of the complete small-prime part among primes above that window. -/
def shiftedPrimeFibre (s : ℤ) (X T b : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => p.Prime ∧ T < p ∧ 0 < (p : ℤ) + s ∧
    smoothPart T (shiftedIndex s p) = b

theorem shiftedPrimeFibre_divides {s : ℤ} {X T b p : ℕ}
    (hp : p ∈ shiftedPrimeFibre s X T b) : (b : ℤ) ∣ (p : ℤ) + s := by
  obtain ⟨hpX, hprime, hpT, hpos, hb⟩ := mem_filter.mp hp
  have hd := smoothPart_dvd T (shiftedIndex_pos hpos).ne'
  rw [hb] at hd
  have hi : (b : ℤ) ∣ (shiftedIndex s p : ℤ) := Int.natCast_dvd_natCast.mpr hd
  rwa [shiftedIndex_cast hpos] at hi

/-- The exact residue progression contains every positive original index
in the fibre; the additional endpoint costs at most one sample. -/
theorem shifted_progression_contains {s : ℤ} {X b p : ℕ}
    (hpX : p ≤ X) (hdiv : (b : ℤ) ∣ (p : ℤ) + s) :
    (p : ℤ) ∈ LambertDigits.Sieve.progressionSet ((-s) % (b : ℤ)) b (X / b + 1) := by
  have hmod : Int.ModEq (b : ℤ) (-s) (p : ℤ) := by
    rw [Int.modEq_iff_dvd]
    simpa only [sub_neg_eq_add] using hdiv
  apply (LambertDigits.Sieve.mem_progression_set _ _ _ _).mpr
  refine ⟨p / b, Nat.lt_succ_of_le (Nat.div_le_div_right hpX), ?_⟩
  have hh : ((p % b : ℕ) : ℤ) = (-s) % (b : ℤ) := by
    rw [Int.natCast_mod]
    exact hmod.symm
  have he := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div p b)
  simpa only [Nat.cast_add, Nat.cast_mul, hh] using he.symm

theorem shiftedPrimeFibre_survives {s : ℤ} {L X T b p : ℕ}
    (hp : p ∈ shiftedPrimeFibre s X T b) :
    (p : ℤ) ∈ twoShiftSurvivors ((-s) % (b : ℤ)) s b (X / b + 1)
      (shiftedSievePrimes L T b s) := by
  obtain ⟨hpX, hprime, hpT, hpos, hb⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨shifted_progression_contains (mem_Icc.mp hpX).2 (shiftedPrimeFibre_divides hp), ?_⟩
  intro r hr
  obtain ⟨hrT, hrL, hrb, hrs⟩ := mem_filter.mp hr
  have hrprime := Nat.prime_of_mem_primesLE hrT
  have hrle := Nat.le_of_mem_primesLE hrT
  constructor
  · intro hrd
    have hrd' : r ∣ p := Int.natCast_dvd_natCast.mp hrd
    have hrp := (Nat.dvd_prime hprime).mp hrd'
    rcases hrp with h1 | h2
    · exact hrprime.ne_one h1
    · omega
  · intro hrd
    have hrn : r ∣ shiftedIndex s p := by
      apply Int.natCast_dvd_natCast.mp
      rwa [shiftedIndex_cast hpos]
    have hrsmooth := (prime_dvd_smoothPart_iff (shiftedIndex_pos hpos).ne' hrprime hrle).mpr hrn
    rw [hb] at hrsmooth
    exact hrb hrsmooth

/-- The fibre count is bounded by the literal two-site sieve on its full progression. -/
theorem shiftedPrimeFibre_card_le_sieve (s : ℤ) (L X T b : ℕ) :
    (shiftedPrimeFibre s X T b).card ≤
      (twoShiftSurvivors ((-s) % (b : ℤ)) s b (X / b + 1)
        (shiftedSievePrimes L T b s)).card := by
  have hsub : (shiftedPrimeFibre s X T b).image (fun p : ℕ => (p : ℤ)) ⊆
      twoShiftSurvivors ((-s) % (b : ℤ)) s b (X / b + 1) (shiftedSievePrimes L T b s) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact shiftedPrimeFibre_survives hq
  simpa only [card_image_of_injective _ (show Function.Injective (fun p : ℕ => (p : ℤ)) from fun a b h => by change (a : ℤ) = (b : ℤ) at h; exact_mod_cast h)] using card_le_card hsub

/-- A crude progression bound remains valid for the large smooth parts. -/
theorem shiftedPrimeFibre_card_le_progression (s : ℤ) (X T b : ℕ) (hb : 0 < b) :
    (shiftedPrimeFibre s X T b).card ≤ X / b + 1 := by
  have hcard := shiftedPrimeFibre_card_le_sieve s 0 X T b
  have hsub : twoShiftSurvivors ((-s) % (b : ℤ)) s b (X / b + 1)
      (shiftedSievePrimes 0 T b s) ⊆ LambertDigits.Sieve.progressionSet ((-s) % (b : ℤ)) b (X / b + 1) :=
    filter_subset _ _
  exact hcard.trans ((card_le_card hsub).trans_eq (LambertDigits.Sieve.progression_set_card _ _ _ hb))

theorem progression_length_le {X b : ℕ} (hb : 0 < b) (hbX : b ≤ 2 * X) :
    ((X / b + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / b := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hbX' : (b : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hbX
  have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) / b := (le_div_iff₀ hb0).mpr (by simpa using hbX')
  have hdiv : ((X / b : ℕ) : ℝ) ≤ (X : ℝ) / b := Nat.cast_div_le
  simp only [Nat.cast_add, Nat.cast_one, mul_div_assoc] at h1 ⊢
  linarith

/-- `lem:shifted-omega`: the two-dimensional upper sieve is
applied to each genuine smooth-part fibre, with its unrestricted modulus.
-/
theorem shiftedPrimeFibre_sieve_bound (s : ℤ) (L X T b : ℕ)
    (hL : max 4 LambertDigits.Sieve.RelativeSieve.sieveThreshold ≤ (L : ℝ))
    (hX : 1 ≤ X) (hlogX : 2 ≤ Real.log (X : ℝ)) (hT : 1 ≤ T)
    (hscale : (T : ℝ) ≤ (X : ℝ) ^ (1 / 176 : ℝ)) (hb : 0 < b) :
    ((shiftedPrimeFibre s X T b).card : ℝ) ≤
      2 * ((X / b + 1 : ℕ) : ℝ) *
        (∏ p ∈ shiftedSievePrimes L T b s, (1 - 2 / (p : ℝ))) +
      (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
  have hP : ∀ p ∈ shiftedSievePrimes L T b s, p.Prime ∧
      max 4 LambertDigits.Sieve.RelativeSieve.sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ T := by
    intro p hp
    obtain ⟨hpT, hpL, hpb, hps⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hpT, hL.trans_lt (by exact_mod_cast hpL),
      by exact_mod_cast Nat.le_of_mem_primesLE hpT⟩
  have hc : ∀ p ∈ shiftedSievePrimes L T b s, p.Coprime b := by
    intro p hp
    exact (hP p hp).1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2.1
  have hs : ∀ p ∈ shiftedSievePrimes L T b s, ¬ (p : ℤ) ∣ s := by
    intro p hp; exact (mem_filter.mp hp).2.2.2
  have hh := two_shift_sieve_upper (X : ℝ) (T : ℝ) (by exact_mod_cast hX)
    hlogX (by exact_mod_cast hT) hscale (shiftedSievePrimes L T b s) hP
    b (X / b + 1) hb hc ((-s) % (b : ℤ)) s hs
  exact le_trans (by exact_mod_cast shiftedPrimeFibre_card_le_sieve s L X T b) hh

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.shiftedIndex_cast
#print axioms LambertDigits.Primes.Shifted.shiftedIndex_pos
#print axioms LambertDigits.Primes.Shifted.shiftedPrimeFibre_divides
#print axioms LambertDigits.Primes.Shifted.shifted_progression_contains
#print axioms LambertDigits.Primes.Shifted.shiftedPrimeFibre_survives
#print axioms LambertDigits.Primes.Shifted.shiftedPrimeFibre_card_le_sieve
#print axioms LambertDigits.Primes.Shifted.shiftedPrimeFibre_card_le_progression
#print axioms LambertDigits.Primes.Shifted.progression_length_le
#print axioms LambertDigits.Primes.Shifted.shiftedPrimeFibre_sieve_bound

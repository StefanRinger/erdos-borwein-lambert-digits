import LambertDigits.Primes.Shifted.Definitions
import LambertDigits.Rates.MertensGlobal

/-! # The uniform logarithmic count for translated primes

A translated prime below X comes from a prime below X+|s|. The original
explicit Chebyshev bound therefore gives one constant for all X>=2;
no unproved asymptotic prime-counting result is needed.
-/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Primes.Shifted

/-- The actual number of positive translated prime indices has a direct
injection into the primes below the translated cutoff. -/
theorem shifted_prime_count_le (s : ℤ) (X : ℕ) :
    ((Icc 1 X).filter (fun a => a ∈ positiveShiftedPrimes s)).card ≤
      Nat.primeCounting (X+s.natAbs) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let f : ℕ → ℕ := fun a => Int.toNat ((a : ℤ)-s)
  have heq (a : ℕ) (ha : a ∈ positiveShiftedPrimes s) :
      (f a : ℤ)=(a : ℤ)-s := by
    obtain ⟨ha, p, hp, he⟩ := ha
    have hh : (a : ℤ)-s=(p : ℤ) := by omega
    simp [f, hh]
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨haX, haS⟩ := mem_filter.mp ha
    obtain ⟨ha1, haX⟩ := mem_Icc.mp haX
    obtain ⟨ha0, p, hp, hap⟩ := haS
    have hfp : f a=p := by
      have hh : (a : ℤ)-s=(p : ℤ) := by omega
      simp [f, hh]
    rw [hfp]
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, hp⟩
    have hs : -s≤(s.natAbs : ℤ) := by
      have hh : -s≤((-s).natAbs : ℤ) := Int.le_natAbs
      simpa using hh
    omega
  · intro a ha b hb hab
    have haS := (mem_filter.mp ha).2
    have hbS := (mem_filter.mp hb).2
    have hfa := heq a haS
    have hfb := heq b hbS
    omega

/-- `lem:ew`: every fixed integer translate of the primes satisfies
the printed logarithmic counting hypothesis, uniformly for all X>=2. -/
theorem shifted_primes_hasLogCountingBound (s : ℤ) :
    HasLogCountingBound (positiveShiftedPrimes s) := by
  refine ⟨4*(1+(s.natAbs : ℝ)), by positivity, ?_⟩
  intro X hX
  have hXr : (2 : ℝ)≤X := by exact_mod_cast hX
  have hY : (1 : ℝ)<(X+s.natAbs : ℕ) := by exact_mod_cast (by omega : 1<X+s.natAbs)
  have hpi := LambertDigits.Rates.primeCounting_le_four_div_log hY
  rw [Nat.floor_natCast] at hpi
  have hcard : (((Icc 1 X).filter (fun a=>a∈positiveShiftedPrimes s)).card : ℝ) ≤
      Nat.primeCounting (X+s.natAbs) := by exact_mod_cast shifted_prime_count_le s X
  have hlogX : 0<Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hXY : (X : ℝ)≤(X+s.natAbs : ℕ) := by exact_mod_cast Nat.le_add_right X s.natAbs
  have hlogXY := Real.log_le_log (by linarith : (0 : ℝ)<X) hXY
  have hnum : 4*(X+s.natAbs : ℕ) ≤ 4*(1+(s.natAbs : ℝ))*X := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) s.natAbs]
  exact hcard.trans (hpi.trans ((div_le_div_of_nonneg_left (by positivity)
    hlogX hlogXY).trans (div_le_div_of_nonneg_right hnum hlogX.le)))

#print axioms shifted_prime_count_le
#print axioms shifted_primes_hasLogCountingBound
end LambertDigits.Primes.Shifted

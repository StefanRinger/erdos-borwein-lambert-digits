import LambertDigits.Collision.FrequencyRates
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.ExceptionRates

/-!
# The global good event in the unmarked minus case

The outer X remains fixed;
in particular, H, P and w do not change with the inner scale u.

For ω, decomposition by distinct prime factors is exact. This unmarked
branch therefore needs neither exclusion of prime squares nor an initial
modulus: small and large primes are truncated together. The coupling may
use the single residue class modulo 1. The common exception for all
0 ≤ b ≤ H is removed before the pair sum.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- The lower prime cutoff, fixed at the outer parameter. -/
def P (X : ℝ) : ℕ := ⌈lambda X ^ (12 : ℕ)⌉₊

/-- The inner upper cutoff; only u, not the exponent, varies in the scale integral. -/
def meanBound (X u : ℝ) : ℝ := u ^ ((lambda X ^ (4 : ℕ))⁻¹)

/-- All primes outside the middle window; primality is enforced at use
by primeFactors/primesLE. -/
def outsidePrimes (X u : ℝ) : Set ℕ :=
  {p | p ≤ P X ∨ meanBound X u < (p : ℝ)}

/-- The number of distinct prime factors in the middle window. -/
def meanCount (X u : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u).card

/-- The number of distinct prime factors outside it, without multiplicities. -/
def outsideCount (X u : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p ∈ outsidePrimes X u).card

/-- Exact prime decomposition, even at n=0; in particular, no squarefreeness
assumption and no hidden remainder event. -/
theorem omega_mean_outside (X u : ℝ) (n : ℕ) :
    omega n = meanCount X u n + outsideCount X u n := by
  rw [array_omega_eq_card]
  have hh := card_filter_add_card_filter_not
    (s := n.primeFactors) (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u)
  simpa only [meanCount, outsideCount, outsidePrimes, Set.mem_setOf_eq,
    not_and_or, not_lt, not_le] using hh.symm

/-- The existing moment (3.32) directly controls the smaller number of
distinct outer prime factors. -/
theorem outside_count_le_omega (X u : ℝ) (n : ℕ) :
    outsideCount X u n ≤ OmegaIn (outsidePrimes X u) n :=
  restricted_primeFactors_card_le_OmegaIn _ _

/-- A single good set for all positive pair gaps up to H. -/
def globalGood (X u : ℝ) (n : ℕ) : Prop :=
  ∀ b ∈ range (H X + 1), outsideCount X u (n + b) ≤ w X

/-- The actual finite exception within an arbitrary source set. -/
def globalBad (X u : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun n => ¬globalGood X u n

/-- The truncated remainder, equal to the actual remainder on the global good event. -/
def remainderCap (X u : ℝ) (n : ℕ) : ℕ := min (outsideCount X u n) (w X)

/-- The remainder difference for a pair, before averaging. -/
def restDelta (X u : ℝ) (n b : ℕ) : ℝ :=
  (remainderCap X u (n + b) : ℝ) - (remainderCap X u n : ℝ)

theorem remainder_cap_le (X u : ℝ) (n : ℕ) : remainderCap X u n ≤ w X :=
  min_le_right _ _

theorem restDelta_abs_le (X u : ℝ) (n b : ℕ) :
    |restDelta X u n b| ≤ (w X : ℝ) := by
  have hn : (remainderCap X u n : ℝ) ≤ w X := by exact_mod_cast remainder_cap_le X u n
  have hnb : (remainderCap X u (n + b) : ℝ) ≤ w X := by
    exact_mod_cast remainder_cap_le X u (n + b)
  have hn0 : (0 : ℝ) ≤ remainderCap X u n := Nat.cast_nonneg _
  have hnb0 : (0 : ℝ) ≤ remainderCap X u (n + b) := Nat.cast_nonneg _
  unfold restDelta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem remainder_cap_eq_on_global_good {X u : ℝ} {n b : ℕ}
    (hn : globalGood X u n) (hb : b ≤ H X) :
    remainderCap X u (n + b) = outsideCount X u (n + b) :=
  min_eq_left (hn b (mem_range.mpr (by omega)))

/-- On the common good set, each ω difference read up to H is the middle
difference plus a remainder bounded everywhere by w. -/
theorem omega_difference_on_global_good {X u : ℝ} {n b : ℕ}
    (hn : globalGood X u n) (hb : b ≤ H X) :
    (omega (n + b) : ℝ) - (omega n : ℝ) - (b : ℝ) =
      ((meanCount X u (n + b) : ℝ) - (meanCount X u n : ℝ) - (b : ℝ)) +
        restDelta X u n b := by
  have hzero := remainder_cap_eq_on_global_good hn (Nat.zero_le (H X))
  simp only [Nat.add_zero] at hzero
  rw [omega_mean_outside X u (n + b), omega_mean_outside X u n]
  simp only [Nat.cast_add, restDelta,
    remainder_cap_eq_on_global_good hn hb, hzero]
  ring

/-- Finite union and Markov from (3.32), with the actual prime set of the
outer window. No assumed big-O notation. -/
theorem global_bad_card_le (X u : ℝ) (S : Finset ℕ) (V : ℕ)
    (hS : ∀ n ∈ S, ∀ b ∈ range (H X + 1), 1 ≤ n + b ∧ n + b ≤ V)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((globalBad X u S).card : ℝ) ≤
      (H X + 1 : ℕ) * z ^ (-(w X : ℝ)) * (V : ℝ) *
        exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ outsidePrimes X u),
          (p : ℝ)⁻¹ + momentError z) := by
  have hh := weighted_shifted_distinct_tail_le (outsidePrimes X u) S
    (range (H X + 1)) (fun _ => (1 : ℝ)) V (β := 1) (B := (w X : ℝ))
    (by norm_num) (by intro n hn; constructor <;> norm_num) hS hz1 hz2
  simp only [one_mul, card_range] at hh
  refine le_trans ?_ hh
  rw [globalBad, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_le_sum
  intro n hn
  by_cases hg : globalGood X u n
  · have hevent : ¬∃ b ∈ range (H X + 1), (w X : ℝ) <
        (((n + b).primeFactors.filter (fun p => p ∈ outsidePrimes X u)).card : ℝ) := by
      rintro ⟨b, hb, hlt⟩
      have hle : (((n + b).primeFactors.filter
          (fun p => p ∈ outsidePrimes X u)).card : ℝ) ≤ (w X : ℝ) := by
        exact_mod_cast hg b hb
      exact not_lt_of_ge hle hlt
    simp only [hg, not_true_eq_false, if_false, hevent, le_refl]
  · have hevent : ∃ b ∈ range (H X + 1), (w X : ℝ) <
        (((n + b).primeFactors.filter (fun p => p ∈ outsidePrimes X u)).card : ℝ) := by
      simpa only [globalGood, outsideCount, not_forall, not_le, Nat.cast_lt, exists_prop] using hg
    simp only [hg, not_false_eq_true, if_true, hevent, le_refl]

/-- The actual normalized exceptional proportion in (u,2u]. -/
def globalException (X u : ℝ) : ℝ :=
  ((globalBad X u (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) / u

/-- The prime reciprocal sum appearing in the moment: both outer end windows. -/
def outsidePrimeSum (X u : ℝ) : ℝ :=
  ∑ p ∈ (⌊3 * u⌋₊).primesLE.filter (fun p => p ∈ outsidePrimes X u), (p : ℝ)⁻¹

theorem global_exception_nonneg (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ globalException X u := by
  unfold globalException
  positivity

/-- Normalization by the inner scale u, while H, w and the lower window
endpoint remain fixed at X. -/
theorem global_exception_moment_le {X u : ℝ} (hu : 1 ≤ u) (hH : (H X : ℝ) ≤ u)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    globalException X u ≤
      3 * (H X + 1 : ℕ) * z ^ (-(w X : ℝ)) *
        exp ((z - 1) * outsidePrimeSum X u + momentError z) := by
  have hu0 : 0 < u := by linarith
  have hs : ∀ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, ∀ b ∈ range (H X + 1),
      1 ≤ n + b ∧ n + b ≤ ⌊3 * u⌋₊ := by
    intro n hn b hb
    have hnn := mem_Ioc.mp hn
    have hbb : b ≤ H X := by have hh := mem_range.mp hb; omega
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
    have hnu : (n : ℝ) ≤ 2 * u :=
      (by exact_mod_cast hnn.2 : (n : ℝ) ≤ ⌊2 * u⌋₊).trans (Nat.floor_le (by positivity))
    have hbu : (b : ℝ) ≤ u := (by exact_mod_cast hbb : (b : ℝ) ≤ H X).trans hH
    push_cast
    linarith
  have hh := global_bad_card_le X u (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ⌊3 * u⌋₊ hs hz1 hz2
  have hfloor : (⌊3 * u⌋₊ : ℝ) ≤ 3 * u := Nat.floor_le (by positivity)
  calc
    globalException X u ≤
        ((H X + 1 : ℕ) * z ^ (-(w X : ℝ)) * (⌊3 * u⌋₊ : ℝ) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z)) / u :=
      div_le_div_of_nonneg_right hh hu0.le
    _ ≤ ((H X + 1 : ℕ) * z ^ (-(w X : ℝ)) * (3 * u) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z)) / u := by
      gcongr
    _ = _ := by
      field_simp

#print axioms omega_mean_outside
#print axioms restDelta_abs_le
#print axioms omega_difference_on_global_good
#print axioms global_bad_card_le
#print axioms global_exception_moment_le

end LambertDigits.Collision

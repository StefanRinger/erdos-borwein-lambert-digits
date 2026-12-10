import LambertDigits.PrimeInputs.Foundations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Positivity

/-!
# Nonnegative distance summands and the actual infimum

Primes below the prescribed prime-value threshold may have arbitrary
values in the unit disk. This section formally justifies omitting
them and arbitrary further primes when proving a lower bound.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

@[simp] theorem norm_archPhase (t : ℝ) (n : ℕ) : ‖archPhase t n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_ePhase (θ : ℝ) : ‖LambertDigits.Collision.ePhase θ‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every individual prime cost is nonnegative; multiplicativity
is not needed for this elementary step. -/
theorem distance_summand_nonneg {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    0 ≤ distanceSummand g χ t p := by
  have hnorm : ‖g p * star (χ (p : ZMod q) * archPhase t p)‖ ≤ 1 := by
    calc
      ‖g p * star (χ (p : ZMod q) * archPhase t p)‖ =
          ‖g p‖ * ‖χ (p : ZMod q)‖ := by simp only [norm_mul, norm_star, norm_archPhase, mul_one]
      _ ≤ 1 * 1 := mul_le_mul (hg p) (χ.norm_le_one _) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm)) (Nat.cast_nonneg p)

theorem distance_square_nonneg {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t Z : ℝ) :
    0 ≤ distanceSquare g χ t Z := by
  exact sum_nonneg fun p _ => distance_summand_nonneg hg χ t p

/-- The explicit sum is actually the square of the literature distance. -/
theorem pretentiousDistance_sq {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t Z : ℝ) :
    pretentiousDistance g χ t Z ^ 2 = distanceSquare g χ t Z :=
  Real.sq_sqrt (distance_square_nonneg hg χ t Z)

/-- A positively controlled modulus range contains at least the
principal character modulo one at t=0. -/
theorem distance_values_nonempty (g : ℕ → ℂ) {Z Q : ℝ} (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) :
    (distanceValues g Z Q).Nonempty := by
  refine ⟨distanceSquare g (1 : DirichletCharacter ℂ 1) 0 Z, 1, by norm_num, ?_,
    (1 : DirichletCharacter ℂ 1), 0, ?_, rfl⟩
  · simpa using hQ
  · simpa using hZ

theorem distance_values_bdd_below {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    (Z Q : ℝ) : BddBelow (distanceValues g Z Q) := by
  refine ⟨0, ?_⟩
  rintro d ⟨q, _, _, χ, t, _, rfl⟩
  exact distance_square_nonneg hg χ t Z

/-- The bound must hold for every modulus, character and real archimedean
parameter before it is passed to the infimum. -/
theorem le_M {g : ℕ → ℂ} {Z Q d : ℝ} (hZ : 0 ≤ Z) (hQ : 1 ≤ Q)
    (hlower : ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Z →
        d ≤ distanceSquare g χ t Z) :
    d ≤ M g Z Q := by
  apply le_csInf (distance_values_nonempty g hZ hQ)
  rintro x ⟨q, hq, hqQ, χ, t, ht, rfl⟩
  exact hlower q hq hqQ χ t ht

theorem M_nonneg {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {Z Q : ℝ} (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) : 0 ≤ M g Z Q := by
  exact le_M hZ hQ fun q _ _ χ t _ => distance_square_nonneg hg χ t Z

theorem m_le_distance_square {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1)
    {Z Q : ℝ} {q : ℕ} (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ Z) :
    M g Z Q ≤ distanceSquare g χ t Z := by
  exact csInf_le (distance_values_bdd_below hg Z Q) ⟨q, hq, hqQ, χ, t, ht, rfl⟩

/-- Arbitrary finite prime blocks may be selected from the full distance sum. -/
theorem sum_distance_summand_le_distance_square {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t Z : ℝ) (P : Finset ℕ) (hP : P ⊆ (⌊Z⌋₊).primesLE) :
    (∑ p ∈ P, distanceSummand g χ t p) ≤ distanceSquare g χ t Z := by
  exact sum_le_sum_of_subset_of_nonneg hP fun p _ _ => distance_summand_nonneg hg χ t p

/-- The principal character equals one at primes above the modulus. -/
theorem principal_prime_eq_one {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hpq : q < p) :
    (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1 := by
  apply MulChar.one_apply
  apply (ZMod.isUnit_iff_coprime p q).mpr
  apply hp.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) hpq

#print axioms distance_summand_nonneg
#print axioms le_M
#print axioms sum_distance_summand_le_distance_square

end LambertDigits.PrimeInputs

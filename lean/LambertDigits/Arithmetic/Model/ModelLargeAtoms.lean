import LambertDigits.Arithmetic.Model.ModelProductCoupling
import LambertDigits.Arithmetic.Model.ModelPoissonOnePrime
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Large atoms of the independent reference law

A prime index contributes factor p to
the core exactly when its categorical hit vector is nonzero. The
moment is computed exactly from the actual independent product law.
The subsequent exponential and Markov bounds require neither a moment
of the arithmetic distribution nor a sieve contract.

The parameters may be arbitrary real numbers p≥1. R/p≤1 is the
necessary condition for the categorical law to be a distribution.
Prime number theory and the weighted prime sum are not assumed here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelLargeAtoms

open DiscreteDistribution ModelOnePrime

set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [Fintype I] [Fintype J]

/-- A prime factor is read at most once per prime index. -/
def coreFactor (p : ℝ) (v : I → ℕ) : ℝ := if v = 0 then 1 else p

/-- The squarefree core of the categorical prime window path. -/
def core (p : J → ℝ) (v : J → I → ℕ) : ℝ :=
  ∏ j, coreFactor (p j) (v j)

theorem core_factor_nonneg (p : ℝ) (hp : 0 ≤ p) (v : I → ℕ) :
    0 ≤ coreFactor p v := by
  unfold coreFactor
  split_ifs <;> positivity

theorem core_nonneg (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (v : J → I → ℕ) :
    0 ≤ core p v :=
  prod_nonneg (fun j _ => core_factor_nonneg (p j) (hp j) (v j))

theorem core_rpow (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (v : J → I → ℕ) (η : ℝ) :
    core p v ^ η = ∏ j, coreFactor (p j) (v j) ^ η :=
  (Real.finsetProd_rpow univ (fun j => coreFactor (p j) (v j))
    (fun j _ => core_factor_nonneg (p j) (hp j) (v j)) η).symm

/-- Arbitrary tests are summable under a categorical mass:
the support consists of the zero vector and unit vectors. -/
theorem categorical_test_has_sum (μ : ℝ) (f : (I → ℕ) → ℝ) :
    HasSum (fun v => categoricalMass μ v * f v)
      ((1 - (Fintype.card I : ℝ) * μ) * f 0 + μ * ∑ i : I, f (unit i)) := by
  have hs := (hasSum_ite_eq (0 : I → ℕ)
    ((1 - (Fintype.card I : ℝ) * μ) * f 0)).add
    (hasSum_sum (fun i (_ : i ∈ (univ : Finset I)) =>
      hasSum_ite_eq (unit i) (μ * f (unit i))))
  rw [← mul_sum] at hs
  apply hs.congr_fun
  intro v
  unfold categoricalMass
  rw [add_mul, sum_mul]
  congr 1
  · by_cases h : v = 0 <;> simp [h]
  · apply sum_congr rfl
    intro i _
    by_cases h : v = unit i <;> simp [h]

/-- The exact single-prime moment; the formula itself holds for every
real power, while η≥0 is used later for Markov. -/
theorem categorical_core_has_sum (p η : ℝ) :
    HasSum (fun v : I → ℕ => categoricalMass p⁻¹ v * coreFactor p v ^ η)
      (1 + ((Fintype.card I : ℝ) / p) * (p ^ η - 1)) := by
  have hs := categorical_test_has_sum (I := I) p⁻¹ (fun v => coreFactor p v ^ η)
  have ht : (1 - (Fintype.card I : ℝ) * p⁻¹) * coreFactor p (0 : I → ℕ) ^ η +
      p⁻¹ * ∑ i : I, coreFactor p (unit i) ^ η =
      1 + ((Fintype.card I : ℝ) / p) * (p ^ η - 1) := by
    simp [coreFactor, unit_ne_zero, div_eq_mul_inv] <;> ring
  rw [ht] at hs
  exact hs

/-- The independent reference law on all prime index vectors. -/
def referenceLaw (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) :
    DiscreteDistribution (J → I → ℕ) :=
  productLaw (fun j => categoricalLaw (p j)⁻¹
    (inv_nonneg.mpr (zero_le_one.trans (hp j)))
    (by simpa only [div_eq_mul_inv] using hR j))

/-- The full weighted series is summable and has the literal Euler
product as its sum, even for an empty prime index set or R=0. -/
theorem reference_core_moment_has_sum (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (η : ℝ) :
    HasSum (fun v => (referenceLaw p hp hR).mass v * core p v ^ η)
      (∏ j, (1 + ((Fintype.card I : ℝ) / p j) * (p j ^ η - 1))) := by
  have hp0 (j : J) : 0 ≤ p j := zero_le_one.trans (hp j)
  have hs := general_product_has_sum
    (fun j (v : I → ℕ) => categoricalMass (p j)⁻¹ v * coreFactor (p j) v ^ η)
    (fun j => 1 + ((Fintype.card I : ℝ) / p j) * (p j ^ η - 1))
    (fun j => categorical_core_has_sum (I := I) (p j) η)
    (fun j v => mul_nonneg
      (categorical_mass_nonneg (inv_nonneg.mpr (hp0 j))
        (by simpa only [div_eq_mul_inv] using hR j) v)
      (Real.rpow_nonneg (core_factor_nonneg (p j) (hp0 j) v) η))
  apply hs.congr_fun
  intro v
  change (∏ j, categoricalMass (p j)⁻¹ (v j)) * core p v ^ η = _
  rw [core_rpow p hp0, prod_mul_distrib]

theorem reference_core_moment (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (η : ℝ) :
    (referenceLaw p hp hR).mean (fun v => core p v ^ η) =
      ∏ j, (1 + ((Fintype.card I : ℝ) / p j) * (p j ^ η - 1)) :=
  (reference_core_moment_has_sum p hp hR η).tsum_eq

/-- The elementary Euler product majorant without importing a prime sum theorem. -/
theorem reference_core_moment_le_exp (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1) (η : ℝ) (hη : 0 ≤ η) :
    (referenceLaw p hp hR).mean (fun v => core p v ^ η) ≤
      Real.exp ((Fintype.card I : ℝ) * ∑ j, (p j ^ η - 1) / p j) := by
  rw [reference_core_moment]
  calc
    _ ≤ ∏ j, Real.exp (((Fintype.card I : ℝ) / p j) * (p j ^ η - 1)) := by
      apply prod_le_prod₀
      · intro j _
        exact add_nonneg zero_le_one (mul_nonneg
          (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hp j)))
          (sub_nonneg.mpr (Real.one_le_rpow (hp j) hη)))
      · intro j _
        simpa only [add_comm] using
          Real.add_one_le_exp (((Fintype.card I : ℝ) / p j) * (p j ^ η - 1))
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

/-- Markov for a fully summable nonnegative power.
The case η=0 is included and gives the trivial bound. -/
theorem markov_rpow {A : Type} (q : DiscreteDistribution A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (η : ℝ) (hη : 0 ≤ η) (M : ℝ)
    (hM : HasSum (fun a => q.mass a * f a ^ η) M) (T : ℝ) (hT : 0 < T) :
    q.eventMass (fun a => T < f a) ≤ M / T ^ η := by
  have hs := q.event_summable (fun a => T < f a)
  have hle : (∑' a, (if T < f a then q.mass a else 0) * T ^ η) ≤
      ∑' a, q.mass a * f a ^ η := by
    apply Summable.tsum_le_tsum _ (hs.mul_right (T ^ η)) hM.summable
    intro a
    by_cases ha : T < f a
    · rw [if_pos ha]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le ha.le hη) (q.nonneg a)
    · rw [if_neg ha, zero_mul]
      exact mul_nonneg (q.nonneg a) (Real.rpow_nonneg (hf a) η)
  rw [hs.tsum_mul_right, hM.tsum_eq] at hle
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hT η)).mpr hle

/-- The reference mass of large cores at any positive threshold. -/
theorem reference_core_tail_le (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) (T : ℝ) (hT : 0 < T) :
    (referenceLaw p hp hR).eventMass (fun v => T < core p v) ≤
      Real.exp ((Fintype.card I : ℝ) * ∑ j, (p j ^ η - 1) / p j) / T ^ η := by
  have hm := markov_rpow (referenceLaw p hp hR) (core p)
    (core_nonneg p (fun j => zero_le_one.trans (hp j))) η hη _
    (reference_core_moment_has_sum p hp hR η) T hT
  have he := reference_core_moment_le_exp p hp hR η hη
  rw [reference_core_moment] at he
  exact hm.trans (div_le_div_of_nonneg_right he (Real.rpow_nonneg hT.le η))

/-- The literal appendix cutoff D_c>N^(1/2), as a pure exponential bound. -/
theorem reference_large_atoms_le (p : J → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hR : ∀ j, (Fintype.card I : ℝ) / p j ≤ 1)
    (η : ℝ) (hη : 0 ≤ η) (N : ℝ) (hN : 0 < N) :
    (referenceLaw p hp hR).eventMass (fun v => N ^ (1 / 2 : ℝ) < core p v) ≤
      Real.exp (-η * Real.log N / 2 +
        (Fintype.card I : ℝ) * ∑ j, (p j ^ η - 1) / p j) := by
  have ht := reference_core_tail_le p hp hR η hη (N ^ (1 / 2 : ℝ))
    (Real.rpow_pos_of_pos hN _)
  have he : Real.exp ((Fintype.card I : ℝ) * ∑ j, (p j ^ η - 1) / p j) /
      (N ^ (1 / 2 : ℝ)) ^ η =
      Real.exp (-η * Real.log N / 2 +
        (Fintype.card I : ℝ) * ∑ j, (p j ^ η - 1) / p j) := by
    rw [← Real.rpow_mul hN.le, Real.rpow_def_of_pos hN, ← Real.exp_sub]
    congr 1
    ring
  exact ht.trans_eq he

#print axioms categorical_test_has_sum
#print axioms reference_core_moment_has_sum
#print axioms reference_core_moment
#print axioms reference_core_moment_le_exp
#print axioms markov_rpow
#print axioms reference_large_atoms_le

end LambertDigits.Arithmetic.Model.ModelLargeAtoms

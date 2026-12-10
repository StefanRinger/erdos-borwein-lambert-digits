import LambertDigits.NumberFields.Quadratic.CorrectionEuler
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The absolutely convergent generating function of chi four -/

noncomputable section
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

theorem chi4AF_two_mul_add_one (j : ℕ) :
    chi4AF (2 * j + 1) = (-1 : ℤ) ^ j := by
  rw [chi4AF_apply, ZMod.χ₄_eq_neg_one_pow (by omega)]
  congr 1
  omega

/-- The genuine positive-index character series, reindexed along the odd
indices and evaluated by the geometric series with ratio `-s^2`. -/
theorem hasSum_chi4AF_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ+ => (chi4AF (n : ℕ) : ℝ) * s ^ (n : ℕ))
      (s / (1 + s ^ 2)) := by
  let d : ℕ → ℕ+ := fun j => ⟨2 * j + 1, by omega⟩
  let F : ℕ+ → ℝ := fun n => (chi4AF (n : ℕ) : ℝ) * s ^ (n : ℕ)
  have hd : Function.Injective d := by
    intro i j hij
    have hh := congrArg (fun n : ℕ+ => (n : ℕ)) hij
    change 2 * i + 1 = 2 * j + 1 at hh
    omega
  have hsupport : Function.support F ⊆ Set.range d := by
    intro n hn
    change F n ≠ 0 at hn
    have hodd : (n : ℕ) % 2 = 1 := by
      by_contra hnot
      have heven : Even (n : ℕ) := Nat.even_iff.mpr (by omega)
      apply hn
      change (chi4AF (n : ℕ) : ℝ) * s ^ (n : ℕ) = 0
      rw [chi4AF_eq_zero_of_even heven]
      norm_num
    refine ⟨(n : ℕ) / 2, ?_⟩
    apply Subtype.ext
    change 2 * ((n : ℕ) / 2) + 1 = (n : ℕ)
    omega
  have hterm (j : ℕ) : F (d j) = s * (-(s ^ 2)) ^ j := by
    change (chi4AF (2 * j + 1) : ℝ) * s ^ (2 * j + 1) = _
    rw [chi4AF_two_mul_add_one]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hneg : (-(s ^ 2)) ^ j = (-1 : ℝ) ^ j * (s ^ 2) ^ j := by
      rw [neg_pow]
    rw [pow_add, pow_mul, pow_one, hneg]
    ring
  have hr : |-(s ^ 2)| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg s)]
    nlinarith
  have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left s
  have hsum : HasSum (fun j : ℕ => F (d j)) (s / (1 + s ^ 2)) := by
    simpa only [hterm, sub_neg_eq_add, div_eq_mul_inv] using hg
  exact (hd.hasSum_iff (fun x hx => by
    by_contra hn
    exact hx (hsupport hn))).mp hsum

theorem summable_chi4AF_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable (fun n : ℕ+ => (chi4AF (n : ℕ) : ℝ) * s ^ (n : ℕ)) :=
  (hasSum_chi4AF_mul_pow hs0 hs1).summable

theorem tsum_chi4AF_mul_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∑' n : ℕ+, (chi4AF (n : ℕ) : ℝ) * s ^ (n : ℕ)) = s / (1 + s ^ 2) :=
  (hasSum_chi4AF_mul_pow hs0 hs1).tsum_eq

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.hasSum_chi4AF_mul_pow
#print axioms LambertDigits.NumberFields.Quadratic.summable_chi4AF_mul_pow

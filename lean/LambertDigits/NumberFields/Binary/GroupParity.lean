import LambertDigits.NumberFields.Binary.GroupMoments
import Mathlib.Algebra.Ring.Parity

/-! # Balanced parity forces an exponent-one class

Balance forces gcd one, even when the parity sign is not a character.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X)

/-- The probability of an odd actual exponent. -/
def oddMass : ℝ := ∑ j : Fin (d.m + 1), if Odd j.val then d.exponentDistribution j else 0

/-- The parity mean is the actual mean of the sign on the group. -/
theorem parityMean_eq_average :
    d.parityMean = (Fintype.card G : ℝ)⁻¹ * ∑ σ : G, d.paritySign σ :=
  d.distribution_sum (fun j => (-1) ^ j.val)

/-- The exact relation between odd mass and parity imbalance. -/
theorem parityMean_eq_one_sub_twice_oddMass : d.parityMean = 1 - 2 * d.oddMass := by
  have he (j : Fin (d.m + 1)) :
      d.exponentDistribution j * (-1 : ℝ) ^ j.val =
        d.exponentDistribution j - 2 * (if Odd j.val then d.exponentDistribution j else 0) := by
    rcases Nat.even_or_odd j.val with h | h
    · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
    · simp [h.neg_one_pow, h]; ring
  unfold parityMean oddMass
  rw [Finset.sum_congr rfl (fun j _ => he j), sum_sub_distrib, ← mul_sum, d.distribution_total]

/-- Balance means exactly that half of the group has odd exponent. -/
theorem oddMass_eq_half (h : d.parityMean = 0) : d.oddMass = 1 / 2 := by
  rw [d.parityMean_eq_one_sub_twice_oddMass] at h
  linarith

variable [Nonempty X]

/-- The genuine exponent-one index. -/
def oneIndex : Fin (d.m + 1) := ⟨1, by have := d.m_pos; omega⟩

variable [MulAction.IsPretransitive G X]

/-- The mean fixed-point count bounds the odd classes except exponent one. -/
theorem seven_oddMass_le :
    7 * d.oddMass ≤ 1 + 6 * d.exponentDistribution d.oneIndex := by
  have hp (j : Fin (d.m + 1)) :
      (if Odd j.val then (7 : ℝ) else 0) ≤
        ((2 : ℝ) ^ j.val - 1) + 6 * (if j = d.oneIndex then 1 else 0) := by
    by_cases hj : j = d.oneIndex
    · subst j; norm_num [oneIndex]
    · by_cases ho : Odd j.val
      · have hj1 : j.val ≠ 1 := by
          intro h; exact hj (Fin.ext h)
        have h3 : 3 ≤ j.val := by
          obtain ⟨k, hk⟩ := ho
          omega
        have hpow : (2 : ℝ) ^ 3 ≤ 2 ^ j.val := pow_le_pow_right₀ (by norm_num) h3
        norm_num at hpow
        simp only [ite_eq_left ho, ite_eq_right hj]
        linarith
      · have hpow : (1 : ℝ) ≤ 2 ^ j.val := one_le_pow₀ (by norm_num)
        simp only [ite_eq_right ho, ite_eq_right hj]
        linarith
  have hw (j : Fin (d.m + 1)) :=
    mul_le_mul_of_nonneg_right (hp j) (d.exponentDistribution_nonneg j)
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin (d.m + 1)))) => hw j)
  have hl : (∑ j : Fin (d.m + 1),
      (if Odd j.val then (7 : ℝ) else 0) * d.exponentDistribution j) = 7 * d.oddMass := by
    unfold oddMass
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hr : (∑ j : Fin (d.m + 1),
      (((2 : ℝ) ^ j.val - 1) + 6 * (if j = d.oneIndex then 1 else 0)) *
        d.exponentDistribution j) = 1 + 6 * d.exponentDistribution d.oneIndex := by
    simp_rw [add_mul, sub_mul]
    rw [sum_add_distrib, sum_sub_distrib]
    have hp' : (∑ j : Fin (d.m + 1), (2 : ℝ) ^ j.val * d.exponentDistribution j) = 2 := by
      simpa only [mul_comm] using d.distribution_binary_moment
    rw [hp']
    simp only [one_mul, d.distribution_total]
    have hz : (∑ j : Fin (d.m + 1),
        6 * (if j = d.oneIndex then (1 : ℝ) else 0) * d.exponentDistribution j) =
        6 * d.exponentDistribution d.oneIndex := by simp
    rw [hz]
    norm_num
  rwa [hl, hr] at hs

/-- Corrected balance forces exponent-one mass at least `5/12`.
-/
theorem one_mass_ge_of_balanced (h : d.parityMean = 0) :
    (5 : ℝ) / 12 ≤ d.exponentDistribution d.oneIndex := by
  have hs := d.seven_oddMass_le
  rw [d.oddMass_eq_half h] at hs
  linarith

/-- Corrected every balanced binary action has gcd one.
-/
theorem gcd_eq_one_of_balanced (h : d.parityMean = 0) : d.gcd = 1 := by
  apply d.gcd_eq_one_of_one_mass d.m_pos
  have hl := d.one_mass_ge_of_balanced h
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 12) hl

/-- In particular, gcd at least two excludes parity balance. -/
theorem parityMean_ne_zero_of_gcd_ge_two (h : 2 ≤ d.gcd) : d.parityMean ≠ 0 := by
  intro hz
  have hg := d.gcd_eq_one_of_balanced hz
  omega

end BinaryActionData
#print axioms BinaryActionData.one_mass_ge_of_balanced
#print axioms BinaryActionData.gcd_eq_one_of_balanced
end LambertDigits.NumberFields.Binary

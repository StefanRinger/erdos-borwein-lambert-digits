import LambertDigits.NumberFields.Binary.GroupData
import Mathlib.Data.Nat.Basic

/-! # Burnside constraints on a binary exponent distribution

the expectation of `2^e` is exactly two. This yields
the zero-class identity, strict positivity, and the sine-tail dominance.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
namespace BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X) [MulAction.IsPretransitive G X] [Nonempty X]

/-- Burnside's mean fixed-point count is exactly one for a transitive action. -/
theorem sum_fixedPointCount :
    (∑ σ : G, fixedPointCount G X σ) = Fintype.card G := by
  letI : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  letI : Unique (MulAction.orbitRel.Quotient G X) :=
    Classical.choice ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance)
  simpa only [fixedPointCount, Fintype.card_unique, one_mul] using
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-- The actual binary exponent has mean power exactly two. -/
theorem distribution_binary_moment :
    (∑ j : Fin (d.m + 1), d.exponentDistribution j * (2 : ℝ) ^ j.val) = 2 := by
  rw [d.distribution_sum]
  have he (σ : G) : (2 : ℝ) ^ (d.exponentIndex σ).val =
      (fixedPointCount G X σ : ℝ) + 1 := by
    exact_mod_cast d.binary σ
  simp_rw [he]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hsum : (∑ σ : G, (fixedPointCount G X σ : ℝ)) = Fintype.card G := by
    exact_mod_cast (sum_fixedPointCount (G := G) (X := X))
  rw [hsum]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [card_univ]
  field_simp
  <;> ring

/-- The mass at exponent zero equals the exact excess of the higher exponents. -/
theorem zero_mass_identity :
    d.exponentDistribution 0 =
      ∑ j ∈ (univ : Finset (Fin (d.m + 1))).filter (fun j => 2 ≤ j.val),
        ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j := by
  have hsum : (∑ j : Fin (d.m + 1),
      ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j) = 0 := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib]
    have hp := d.distribution_binary_moment
    have ht := d.distribution_total
    rw [← mul_sum, ht]
    simpa [mul_comm] using sub_eq_zero.mpr hp
  have he : (∑ j : Fin (d.m + 1),
      ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j) =
      -d.exponentDistribution 0 +
      ∑ j ∈ (univ : Finset (Fin (d.m + 1))).filter (fun j => 2 ≤ j.val),
        ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j := by
    rw [sum_filter]
    have hsplit (j : Fin (d.m + 1)) :
        ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j =
          (if j = 0 then -d.exponentDistribution 0 else 0) +
          (if 2 ≤ j.val then ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j else 0) := by
      by_cases hj : j = 0
      · subst j; norm_num
      · have hj0 : j.val ≠ 0 := by simpa using hj
        by_cases hj2 : 2 ≤ j.val
        · simp [hj, hj2]
        · have hj1 : j.val = 1 := by omega
          simp [hj, hj2, hj1]
    calc
      _ = ∑ j : Fin (d.m + 1), ((if j = 0 then -d.exponentDistribution 0 else 0) +
          (if 2 ≤ j.val then ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j else 0)) :=
        sum_congr rfl (fun j _ => hsplit j)
      _ = _ := by rw [sum_add_distrib]; simp
  linarith

/-- A root set of size at least two forces the top exponent to be at least two. -/
theorem two_le_m (hX : 2 ≤ Fintype.card X) : 2 ≤ d.m := by
  have hdeg := d.degree_eq
  by_contra hm
  have hm' : d.m = 0 ∨ d.m = 1 := by omega
  rcases hm' with hm' | hm' <;> simp [hm'] at hdeg <;> omega

/-- The zero-exponent class has strictly positive mass. -/
theorem zero_mass_pos (hX : 2 ≤ Fintype.card X) : 0 < d.exponentDistribution 0 := by
  rw [d.zero_mass_identity]
  have hm := d.two_le_m hX
  let j : Fin (d.m + 1) := ⟨d.m, Nat.lt_succ_self _⟩
  apply lt_of_lt_of_le (b := ((2 : ℝ) ^ d.m - 2) * d.exponentDistribution j)
  · apply mul_pos _ d.top_mass_pos
    have hp : (2 : ℝ) ^ 2 ≤ 2 ^ d.m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at hp
    linarith
  · change ((2 : ℝ) ^ j.val - 2) * d.exponentDistribution j ≤ _
    refine Finset.single_le_sum (f := fun k : Fin (d.m + 1) =>
      ((2 : ℝ) ^ k.val - 2) * d.exponentDistribution k) (a := j) ?_ ?_
    · intro k hk
      apply mul_nonneg _ (d.exponentDistribution_nonneg k)
      have hk2 := (mem_filter.mp hk).2
      have hp : (2 : ℝ) ^ 2 ≤ 2 ^ k.val := pow_le_pow_right₀ (by norm_num) hk2
      norm_num at hp
      linarith
    · simp [j, hm]

/-- The high-exponent sine tail consumes at most half the zero-class mass. -/
theorem sine_tail_le_half_zero :
    (∑ j ∈ (univ : Finset (Fin (d.m + 1))).filter (fun j => 2 ≤ j.val),
      ((j.val : ℝ) - 1) * d.exponentDistribution j) ≤ d.exponentDistribution 0 / 2 := by
  rw [d.zero_mass_identity, sum_div]
  apply sum_le_sum
  intro j hj
  have hp : 2 * (j.val : ℝ) ≤ (2 : ℝ) ^ j.val := by
    exact_mod_cast Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) j.val
  have hn := d.exponentDistribution_nonneg j
  nlinarith

/-- The precise positive margin used in the imaginary-part comparison. -/
theorem sine_margin (hX : 2 ≤ Fintype.card X) :
    0 < d.exponentDistribution 0 / 2 ∧
      d.exponentDistribution 0 / 2 ≤ d.exponentDistribution 0 -
        ∑ j ∈ (univ : Finset (Fin (d.m + 1))).filter (fun j => 2 ≤ j.val),
          ((j.val : ℝ) - 1) * d.exponentDistribution j := by
  constructor
  · exact div_pos (d.zero_mass_pos hX) (by norm_num)
  · linarith [d.sine_tail_le_half_zero]

end BinaryActionData
#print axioms BinaryActionData.distribution_binary_moment
#print axioms BinaryActionData.zero_mass_identity
#print axioms BinaryActionData.sine_margin
end LambertDigits.NumberFields.Binary

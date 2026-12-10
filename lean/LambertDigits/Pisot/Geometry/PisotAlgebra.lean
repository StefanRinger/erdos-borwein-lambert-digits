import LambertDigits.Pisot.Geometry.Definitions

/-! # Integer Pisot bases and the degree dichotomy

These lemmas connect the literal minimal-polynomial definition to the
integer/noninteger split in Theorem. No Pisot standard-theory assumption
is used here.
-/

namespace LambertDigits.Pisot.Geometry

theorem minpoly_natCast (B : ℕ) :
    minpoly ℤ (B : ℝ) = Polynomial.X - Polynomial.C (B : ℤ) := by
  simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) (B : ℤ)
    (show Function.Injective (algebraMap ℤ ℝ) from Int.cast_injective)

theorem isPisot_natCast (B : ℕ) (hB : 2 ≤ B) : IsPisot (B : ℝ) := by
  refine ⟨by exact_mod_cast (show 1 < B by omega), ?_, ?_⟩
  · have h : IsIntegral ℤ (algebraMap ℤ ℝ (B : ℤ)) := isIntegral_algebraMap
    simpa using h
  · intro z hz hne
    rw [minpoly_natCast] at hz
    have heq : z = (B : ℂ) := sub_eq_zero.mp (by simpa using hz)
    exact (hne (by simpa using heq)).elim

theorem pisotDegree_natCast (B : ℕ) : pisotDegree (B : ℝ) = 1 := by
  rw [pisotDegree, minpoly_natCast, Polynomial.natDegree_X_sub_C]

theorem pisotDegree_pos {β : ℝ} (hβ : IsPisot β) : 0 < pisotDegree β :=
  minpoly.natDegree_pos hβ.2.1

theorem pisotDegree_eq_one_iff_integer (β : ℝ) :
    pisotDegree β = 1 ↔ IsIntegerBase β := by
  rw [pisotDegree, minpoly.natDegree_eq_one_iff]
  change (∃ z : ℤ, (z : ℝ) = β) ↔ ∃ z : ℤ, β = (z : ℝ)
  exact exists_congr fun z => eq_comm

theorem two_le_pisotDegree_of_not_integer {β : ℝ}
    (hβ : IsPisot β) (hnot : ¬ IsIntegerBase β) : 2 ≤ pisotDegree β := by
  have hp := pisotDegree_pos hβ
  have hn : pisotDegree β ≠ 1 :=
    fun h => hnot ((pisotDegree_eq_one_iff_integer β).mp h)
  omega

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.isPisot_natCast
#print axioms LambertDigits.Pisot.Geometry.pisotDegree_eq_one_iff_integer
#print axioms LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer

import LambertDigits.Pisot.Parry.Assumptions
import LambertDigits.Pisot.Parry.GenericToNormal
import LambertDigits.Pisot.Parry.NormalToGeneric

/-! # The exact Bertrand--Mathis equivalence

Both directions use the greedy, Parry and torus definitions.
The all-Pisot theorem supplies the integer-case branch.
-/

namespace LambertDigits.Pisot.Parry

/-- The exact original Bertrand--Mathis proposition follows from its two directions. -/
theorem bertrand_mathis_from_directions :
    bmGenericToNormal → bmNormalToGeneric →
      LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger := by
  intro hGN hNG β hβ hInt t
  exact ⟨hNG β hβ hInt t, hGN β hβ hInt t⟩

/-- The first requested direction, for every noninteger Pisot base and real t. -/
theorem bm_generic_to_normal : bmGenericToNormal := by
  intro β hβ _ t ht
  exact isBetaNormal_of_haarGeneric hβ t ht

/-- The second requested direction, for every noninteger Pisot base and real t. -/
theorem bm_normal_to_generic : bmNormalToGeneric := by
  intro β hβ _ t ht
  exact haarGeneric_of_isBetaNormal hβ t ht

/-- The requested literal endpoint, without mathematical input assumptions. -/
theorem bertrandMathis :
    LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger :=
  bertrand_mathis_from_directions bm_generic_to_normal bm_normal_to_generic

/-- The literal all-Pisot Lemma, retaining the existing integer proof.
-/
theorem lemma_9_2_ii {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (t : ℝ) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β t ↔
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.Pisot.Geometry.lemma_9_2_ii bertrandMathis hβ t

/-- The split is logically equivalent to the stated proposition;
    it supplies no additional analytic or algebraic assertion. -/
theorem bertrand_mathis_iff_directions :
    LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger ↔
      bmGenericToNormal ∧ bmNormalToGeneric := by
  constructor
  · intro h
    exact ⟨fun β hβ hInt t => (h β hβ hInt t).mpr,
      fun β hβ hInt t => (h β hβ hInt t).mp⟩
  · rintro ⟨hGN, hNG⟩
    exact bertrand_mathis_from_directions hGN hNG

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.bertrand_mathis_from_directions
#print axioms LambertDigits.Pisot.Parry.bm_generic_to_normal
#print axioms LambertDigits.Pisot.Parry.bm_normal_to_generic
#print axioms LambertDigits.Pisot.Parry.bertrandMathis
#print axioms LambertDigits.Pisot.Parry.lemma_9_2_ii
#print axioms LambertDigits.Pisot.Parry.bertrand_mathis_iff_directions
#check LambertDigits.Pisot.Parry.bertrand_mathis_from_directions
#check LambertDigits.Pisot.Parry.bm_generic_to_normal
#check LambertDigits.Pisot.Parry.bm_normal_to_generic
#check LambertDigits.Pisot.Parry.bertrandMathis
#check LambertDigits.Pisot.Parry.lemma_9_2_ii
#check LambertDigits.Pisot.Parry.bertrand_mathis_iff_directions

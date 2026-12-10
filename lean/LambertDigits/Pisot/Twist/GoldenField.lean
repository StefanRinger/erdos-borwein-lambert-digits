import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

/-! # The exact equality of the two real quadratic fields -/

noncomputable section
namespace LambertDigits.Pisot.Twist

theorem adjoin_goldenRatio_eq_adjoin_sqrt_five :
    IntermediateField.adjoin ℚ ({Real.goldenRatio} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = Real.goldenRatio := Set.mem_singleton_iff.mp hx
    subst x
    let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
    have hroot : Real.sqrt 5 ∈ K := IntermediateField.mem_adjoin_simple_self ℚ _
    change Real.goldenRatio ∈ K
    rw [Real.goldenRatio]
    exact K.div_mem (K.add_mem K.one_mem hroot) (K.natCast_mem 2)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = Real.sqrt 5 := Set.mem_singleton_iff.mp hx
    subst x
    let K := IntermediateField.adjoin ℚ ({Real.goldenRatio} : Set ℝ)
    have hphi : Real.goldenRatio ∈ K := IntermediateField.mem_adjoin_simple_self ℚ _
    change Real.sqrt 5 ∈ K
    have he : Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
      rw [Real.goldenRatio]
      ring
    rw [he]
    exact K.sub_mem (K.mul_mem (K.natCast_mem 2) hphi) K.one_mem

theorem not_mem_sqrt_five_of_not_mem_goldenRatio {t : ℝ}
    (ht : t ∉ IntermediateField.adjoin ℚ ({Real.goldenRatio} : Set ℝ)) :
    t ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  rwa [← adjoin_goldenRatio_eq_adjoin_sqrt_five]

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.adjoin_goldenRatio_eq_adjoin_sqrt_five
#print axioms LambertDigits.Pisot.Twist.not_mem_sqrt_five_of_not_mem_goldenRatio

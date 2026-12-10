
import LambertDigits.Applications.Extensions.CharacterDensities

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
/-- Paper: rem:res-partial-scope (Remark G.5), the genuine ordered
source-pair predicate in unit class one does not depend on window depth.
-/
theorem modFourClassPairAtOne (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (n m : ℕ) :
    (modFourPureData hAbel).IsClassPair 1 R 1 n m ↔
      (modFourPureData hAbel).IsClassPair 1 1 1 n m := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.IsClassPair,
    modFourPureUnit, modFourOneResidue R hR]
  norm_num

/-- Paper: rem:res-partial-scope (Remark G.5), other original unit
classes have no pair at all.
-/
theorem modFourClassPairImpossible (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (γ : ℕ) (hγ : γ ≠ 1) (n m : ℕ) :
    ¬ (modFourPureData hAbel).IsClassPair 1 R γ n m := by
  have hγZ : (1 : ℤ) ≠ (γ : ℤ) := by exact_mod_cast Ne.symm hγ
  have hmod : (1 : ℤ) % (2 : ℤ) ^ R = 1 := by
    simpa using modFourOneResidue R hR
  simp [LambertDigits.NumberFields.Galois.PartiallyActiveData.IsClassPair, modFourPureUnit, hmod, hγZ]

/-- Paper: rem:res-partial-scope (Remark G.5), the actual finite
collision statistic is unchanged by the window depth.
-/
theorem modFourCollisionAtOne (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (Y : ℝ) :
    (modFourPureData hAbel).collision 1 R 1 Y =
      (modFourPureData hAbel).collision 1 1 1 Y := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collision, LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionCount,
    modFourClassPairAtOne hAbel R hR]

/-- Paper: rem:res-partial-scope (Remark G.5), every other finite
collision statistic is identically zero.
-/
theorem modFourCollisionZero (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (γ : ℕ) (hγ : γ ≠ 1) (Y : ℝ) :
    (modFourPureData hAbel).collision 1 R γ Y = 0 := by
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.collision, LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionCount,
    modFourClassPairImpossible hAbel R hR γ hγ,
    filter_false, card_empty, Nat.cast_zero, zero_div]

/-- Paper: rem:res-partial-scope (Remark G.5), the original positive
parts are summed over actual U-classes before the dilation average.
Only class one contributes.
-/
theorem modFourPointExcessAtOne (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (Y : ℝ) :
    (modFourPureData hAbel).pointExcess 1 R Y =
      max 0 ((modFourPureData hAbel).collision 1 1 1 Y -
        (modFourPureData hAbel).collisionConstant 1 1 1) := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.pointExcess
  rw [Finset.sum_eq_single 1]
  · rw [modFourCollisionAtOne hAbel R hR,
      modFourCollisionConstantAtOne hAbel R hR]
  · intro γ hmem hγ
    rw [modFourCollisionZero hAbel R hR γ hγ,
      modFourCollisionConstantZero hAbel R hR γ hγ]
    norm_num
  · intro hnot
    exfalso
    apply hnot
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (modFourUnitClass R hR).isLt, by norm_num⟩

/-- Paper: rem:res-partial-scope (Remark G.5), exact R-invariance of
the original paper excess, not of a finer proxy or an individual term.
-/
theorem modFourPaperExcessIndependent (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (Y : ℝ) :
    (modFourPureData hAbel).paperExcess 1 R Y =
      (modFourPureData hAbel).paperExcess 1 1 Y := by
  have hp (x : ℝ) : (modFourPureData hAbel).pointExcess 1 R x =
      (modFourPureData hAbel).pointExcess 1 1 x :=
    (modFourPointExcessAtOne hAbel R hR x).trans
      (modFourPointExcessAtOne hAbel 1 (by norm_num) x).symm
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.paperExcess, hp]

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourClassPairAtOne
#print axioms LambertDigits.Applications.Extensions.modFourClassPairImpossible
#print axioms LambertDigits.Applications.Extensions.modFourCollisionAtOne
#print axioms LambertDigits.Applications.Extensions.modFourCollisionZero
#print axioms LambertDigits.Applications.Extensions.modFourPointExcessAtOne
#print axioms LambertDigits.Applications.Extensions.modFourPaperExcessIndependent

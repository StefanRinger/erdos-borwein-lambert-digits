
import LambertDigits.Applications.Extensions.CharacterLocalData

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
/-- Paper: rem:res-partial-scope (Remark G.5), exact equality with
LambertDigits.Pairs.Arithmetic' original N_{j+1,0,1}(m), before any weak-limit argument.
-/
theorem modFourOriginalCellCount (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (m j : ℕ) :
    LambertDigits.Pairs.Arithmetic.paperCellCount (modFourPureData hAbel) 1 R m j 0 (modFourUnitClass R hR) =
      fullHeightMultiplicity modFourHeight ((m : ℤ) + (j : ℤ) + 1) := by
  have hB : (1 : ℤ) < (((2 ^ 1) ^ R : ℕ) : ℤ) := by
    exact_mod_cast (modFourUnitClass R hR).isLt
  have hmod : (1 : ℤ) % (((2 ^ 1) ^ R : ℕ) : ℤ) = 1 :=
    Int.emod_eq_of_lt (by norm_num) hB
  norm_num only [pow_one, Nat.cast_pow, Nat.cast_ofNat] at hmod
  unfold LambertDigits.Pairs.Arithmetic.paperCellCount fullHeightMultiplicity
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  simp [modFourPureUnit, modFourPureHeight, modFourPureSubcell,
    modFourUnitClass, hmod, Nat.cast_add]

/-- Paper: rem:res-partial-scope (Remark G.5), every four-window has
a zero coordinate in the actual LambertDigits.Pairs.Arithmetic original process.
-/
theorem modFourOriginalFourWindowHasZero (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (m : ℕ) :
    ∃ j : Fin 4,
      LambertDigits.Pairs.Arithmetic.paperCellCount (modFourPureData hAbel) 1 R m j.val 0
        (modFourUnitClass R hR) = 0 := by
  obtain ⟨j, hj⟩ := modFourNoFourFullFibers (m : ℤ)
  refine ⟨j, ?_⟩
  rw [modFourOriginalCellCount]
  exact hj

/-- Paper: rem:res-partial-scope (Remark G.5), the exact four-positive-
counts event is empty on every finite sample of original centers.
-/
theorem modFourOriginalPositiveFourEventEmpty (hAbel : ModFourPrimeAbelBound)
    (R : ℕ) (hR : 0 < R) (S : Finset ℕ) :
    (S.filter fun m => ∀ j : Fin 4,
      1 ≤ LambertDigits.Pairs.Arithmetic.paperCellCount (modFourPureData hAbel) 1 R m j.val 0
        (modFourUnitClass R hR)).card = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro m hm hall
  obtain ⟨j, hj⟩ := modFourOriginalFourWindowHasZero hAbel R hR m
  have hh := hall j
  omega

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourOriginalCellCount
#print axioms LambertDigits.Applications.Extensions.modFourOriginalFourWindowHasZero
#print axioms LambertDigits.Applications.Extensions.modFourOriginalPositiveFourEventEmpty

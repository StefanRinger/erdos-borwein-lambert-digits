import LambertDigits.NumberFields.Binary.PrimeData
import LambertDigits.NumberFields.Binary.GroupEvenIdentity
import LambertDigits.NumberFields.Binary.CompositumSplitting

/-! # Actual even local exponents at completely split primes

Complete splitting in the
literal root splitting field makes its actual Frobenius the identity;
the proved even identity exponent gives the required positive sign.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LambertDigits.NumberFields.Ideals LambertDigits.Applications.Classical Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary

variable (K : Type*) [Field K] [NumberField K]

/-- A fixed finite set contains every exception to the split-prime sign formula. -/
def splitParityExceptions : Finset ℕ :=
  idealRamifiedPrimes K ∪ normalSplitExceptions (FieldSplittingField K)

/-- At every remaining completely split prime, the actual prime color is the identity exponent. -/
theorem fieldPrimeColor_eq_m_of_split (h : HasBinaryValues K) {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ splitParityExceptions K)
    (hsplit : p ∈ idealCompletelySplitPrimes (FieldSplittingField K)) :
    (fieldPrimeColor K h p).val = (fieldBinaryAction K h).m := by
  have hK : p ∉ idealRamifiedPrimes K := fun hh => hgood (mem_union_left _ hh)
  have hL : p ∉ normalSplitExceptions (FieldSplittingField K) :=
    fun hh => hgood (mem_union_right _ hh)
  have hu : p ∉ idealRamifiedPrimes (FieldSplittingField K) :=
    fun hh => hL (mem_union_left _ hh)
  have hl : p ∉ localFrobeniusExceptions (FieldSplittingField K) :=
    fun hh => hL (mem_union_right _ hh)
  have hfix := (primeFrobenius_fixes_iff_split
    (FieldSplittingField K) (FieldSplittingField K) hp hu hl (fieldPrimeAbove K ⟨p, hp⟩)).mpr hsplit
  have hF : fieldFrobenius K ⟨p, hp⟩ = 1 := by
    apply AlgEquiv.ext
    intro x
    simpa only [fieldFrobenius, Algebra.algebraMap_self, RingHom.id_apply,
      AlgEquiv.one_apply] using hfix x
  rw [fieldPrimeColor_val K h hp, ← field_exponent_eq_local K h ⟨p, hp⟩ hK, hF]
  rfl

/-- The parity of the actual local exponent is positive in the balanced case. -/
theorem fieldPrimeColor_even_of_split (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hbal : (fieldBinaryAction K h).parityMean = 0)
    {p : ℕ} (hp : p.Prime) (hgood : p ∉ splitParityExceptions K)
    (hsplit : p ∈ idealCompletelySplitPrimes (FieldSplittingField K)) :
    Even (fieldPrimeColor K h p).val := by
  rw [fieldPrimeColor_eq_m_of_split K h hp hgood hsplit]
  exact (fieldBinaryAction K h).m_even_of_balanced
    (by simpa only [fieldRoots_fintypeCard] using hdegree) hbal

#print axioms fieldPrimeColor_eq_m_of_split
#print axioms fieldPrimeColor_even_of_split
end LambertDigits.NumberFields.Binary

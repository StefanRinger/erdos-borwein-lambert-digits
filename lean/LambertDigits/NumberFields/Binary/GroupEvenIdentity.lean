import LambertDigits.NumberFields.Binary.GroupPrimitiveContradiction
import LambertDigits.NumberFields.Binary.PrimitivePrimeOdd
import LambertDigits.NumberFields.Binary.FieldGroup

/-! # Balanced binary actions have even identity exponent

The argument includes the elementary primitive-prime existence theorem.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X) [Nonempty X]
variable [MulAction.IsPretransitive G X] [FaithfulSMul G X]

/-- The literal exponent at the identity is even in every balanced nontrivial binary action. -/
theorem m_even_of_balanced (hX : 2 ≤ Fintype.card X) (hbal : d.parityMean = 0) :
    Even d.m := by
  rcases Nat.even_or_odd d.m with he | ho
  · exact he
  · have hm2 := d.two_le_m hX
    have hm3 : 3 ≤ d.m := by obtain ⟨k, hk⟩ := ho; omega
    obtain ⟨p, hp, hp2, horder⟩ := exists_prime_order_two_of_odd hm3 ho
    have hpM : p ∣ 2 ^ d.m - 1 :=
      (prime_dvd_two_pow_sub_one_iff_order_dvd p d.m).mpr (horder ▸ dvd_rfl)
    have hpdeg : p ∣ Fintype.card X := by simpa only [d.degree_eq, Nat.add_sub_cancel] using hpM
    have hprimitive (e : ℕ) (he : e ≤ d.m) (hpe : p ∣ 2 ^ e - 1) : e = 0 ∨ e = d.m := by
      have hme : d.m ∣ e := by
        rw [← horder]
        exact (prime_dvd_two_pow_sub_one_iff_order_dvd p e).mp hpe
      by_cases he0 : e = 0
      · exact Or.inl he0
      · exact Or.inr (le_antisymm he (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hme))
    exact (d.parityMean_ne_zero_of_odd_primitive ho p hp hp2 hpdeg hprimitive hbal).elim

/-- The identity sign in balanced cases is exactly positive. -/
theorem paritySign_one_of_balanced (hX : 2 ≤ Fintype.card X) (hbal : d.parityMean = 0) :
    d.paritySign 1 = 1 := by
  exact (d.m_even_of_balanced hX hbal).neg_one_pow

end LambertDigits.NumberFields.Binary.BinaryActionData
#print axioms LambertDigits.NumberFields.Binary.BinaryActionData.m_even_of_balanced
#print axioms LambertDigits.NumberFields.Binary.BinaryActionData.paritySign_one_of_balanced

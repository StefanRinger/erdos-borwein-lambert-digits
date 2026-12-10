import LambertDigits.NumberFields.Binary.GroupOddConjugation

/-! # The finite group contradiction from a primitive prime

The arithmetic prime-existence theorem is kept separate from this complete
finite action argument.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X) [Nonempty X]
variable [MulAction.IsPretransitive G X] [FaithfulSMul G X]

/-- An odd identity exponent cannot be balanced when the degree has a primitive prime divisor. -/
theorem parityMean_ne_zero_of_odd_primitive
    (hm : Odd d.m) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hpdeg : p ∣ Fintype.card X)
    (hprimitive : ∀ e ≤ d.m, p ∣ 2 ^ e - 1 → e = 0 ∨ e = d.m) :
    d.parityMean ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let x : X := Classical.choice inferInstance
  have hx : Fintype.card X ∣ Fintype.card G := by
    have h := (MulAction.stabilizer G x).index_dvd_card
    simpa only [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card] using h
  have hpG : p ∣ Fintype.card G := hpdeg.trans hx
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card (G := G) p hpG
  intro hbal
  have hc := d.odd_card_modEq_one hm p hpdeg hprimitive τ hτ
  have h2 := hc.mul_left 2
  rw [d.twice_odd_card hbal, mul_one] at h2
  have hpdiv : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp (h2.symm.trans hpG.modEq_zero_nat)
  have := Nat.le_of_dvd (by decide : 0 < 2) hpdiv
  omega

end LambertDigits.NumberFields.Binary.BinaryActionData
#print axioms LambertDigits.NumberFields.Binary.BinaryActionData.parityMean_ne_zero_of_odd_primitive

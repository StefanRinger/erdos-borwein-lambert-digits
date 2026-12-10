import LambertDigits.NumberFields.Binary.GroupParity
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Prime-order orbits in the genuine binary group action
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]

/-- Fixed points of the cyclic subgroup are precisely fixed points of its generator. -/
def cyclicFixedEquiv (τ : G) :
    MulAction.fixedPoints (Subgroup.zpowers τ) X ≃ MulAction.fixedBy X τ where
  toFun x := ⟨x.1, x.2 ⟨τ, Subgroup.mem_zpowers τ⟩⟩
  invFun x := ⟨x.1, by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
    change (h : G) • x.1 = x.1
    rw [← hk]
    exact MulAction.mem_fixedBy_zpow x.2 k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The literal fixed-point count is congruent to the degree modulo a prime order. -/
theorem primeOrder_fixedPointCount_modEq (τ : G) (p : ℕ) [Fact p.Prime]
    (hτ : orderOf τ = p) :
    Fintype.card X ≡ fixedPointCount G X τ [MOD p] := by
  have hp : IsPGroup p (Subgroup.zpowers τ) :=
    IsPGroup.of_card (n := 1) (by simpa only [Nat.card_zpowers, pow_one] using hτ)
  have h := hp.card_modEq_card_fixedPoints X
  rw [Nat.card_congr (cyclicFixedEquiv (X := X) τ)] at h
  simpa only [Nat.card_eq_fintype_card, fixedPointCount] using h

namespace BinaryActionData
variable (d : BinaryActionData G X)

/-- Conjugation preserves the actual binary exponent. -/
theorem exponent_conj (a σ : G) : d.exponent (a * σ * a⁻¹) = d.exponent σ := by
  apply Nat.pow_right_injective (by decide : 1 < 2)
  change 2 ^ d.exponent (a * σ * a⁻¹) = 2 ^ d.exponent σ
  rw [d.binary, d.binary]
  congr 1
  unfold fixedPointCount
  apply Fintype.card_congr
  refine {
    toFun := fun x => ⟨a⁻¹ • x.1, ?_⟩
    invFun := fun x => ⟨a • x.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := congrArg (fun y : X => a⁻¹ • y) x.2
    change σ • (a⁻¹ • x.1) = a⁻¹ • x.1
    simpa only [mul_smul, inv_smul_smul] using h
  · change (a * σ * a⁻¹) • (a • x.1) = a • x.1
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun y : X => a • y) x.2
  · intro x; exact Subtype.ext (smul_inv_smul _ _)
  · intro x; exact Subtype.ext (inv_smul_smul _ _)

/-- In a faithful action the maximal exponent occurs only at the identity. -/
theorem exponent_eq_m_iff [FaithfulSMul G X] (σ : G) :
    d.exponent σ = d.m ↔ σ = 1 := by
  constructor
  · intro h
    have hc : fixedPointCount G X σ = Fintype.card X := by
      have hσ := d.binary σ
      rw [h, d.degree_eq] at hσ
      omega
    exact MulAction.fixedBy_eq_univ_iff_eq_one.mp
      ((set_fintype_card_eq_univ_iff _).mp hc)
  · rintro rfl; rfl

/-- A primitive prime divisor forces a nonidentity prime-order element to be fixed-point free. -/
theorem exponent_eq_zero_of_primeOrder [FaithfulSMul G X]
    (p : ℕ) [Fact p.Prime] (hpdeg : p ∣ Fintype.card X)
    (hprimitive : ∀ e ≤ d.m, p ∣ 2 ^ e - 1 → e = 0 ∨ e = d.m)
    (τ : G) (hτ : orderOf τ = p) : d.exponent τ = 0 := by
  have hdvd : p ∣ fixedPointCount G X τ := Nat.modEq_zero_iff_dvd.mp
    ((primeOrder_fixedPointCount_modEq (X := X) τ p hτ).symm.trans hpdeg.modEq_zero_nat)
  have hbinary : 2 ^ d.exponent τ - 1 = fixedPointCount G X τ := by
    rw [d.binary]; omega
  rcases hprimitive _ (d.exponent_le τ) (hbinary ▸ hdvd) with h | h
  · exact h
  · have hτ1 := (d.exponent_eq_m_iff τ).mp h
    have hp := (Fact.out : p.Prime).one_lt
    simp only [hτ1, orderOf_one] at hτ
    omega

end BinaryActionData
#print axioms primeOrder_fixedPointCount_modEq
#print axioms BinaryActionData.exponent_conj
#print axioms BinaryActionData.exponent_eq_zero_of_primeOrder
end LambertDigits.NumberFields.Binary

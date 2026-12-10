import LambertDigits.NumberFields.Binary.GroupPrimeOrbits

/-! # Centralizers of primitive-prime elements

The fixed set of a commuting element is a union of genuine cyclic orbits.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]

/-- Restriction of the cyclic action to the fixed set of a commuting element. -/
def centralFixedMulAction (τ σ : G) (h : Commute τ σ) :
    MulAction (Subgroup.zpowers τ) (MulAction.fixedBy X σ) where
  smul a x := ⟨(a : G) • x.1, by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
    change σ • ((a : G) • x.1) = (a : G) • x.1
    rw [← hk, ← mul_smul, (h.zpow_left k).symm.eq, mul_smul]
    exact congrArg (fun y : X => τ ^ k • y) x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul a b x := Subtype.ext (mul_smul (a : G) (b : G) x.1)

/-- A fixed-point-free prime-order element forces divisibility for every commuting fixed set. -/
theorem prime_dvd_fixedPointCount_of_commute (τ σ : G) (p : ℕ) [Fact p.Prime]
    (hτ : orderOf τ = p) (hfree : fixedPointCount G X τ = 0)
    (h : Commute τ σ) : p ∣ fixedPointCount G X σ := by
  letI := centralFixedMulAction (X := X) τ σ h
  have hp : IsPGroup p (Subgroup.zpowers τ) :=
    IsPGroup.of_card (n := 1) (by simpa only [Nat.card_zpowers, pow_one] using hτ)
  have he : IsEmpty (MulAction.fixedBy X τ) :=
    Fintype.card_eq_zero_iff.mp hfree
  have hi : IsEmpty (MulAction.fixedPoints (Subgroup.zpowers τ) (MulAction.fixedBy X σ)) := by
    refine ⟨fun x => ?_⟩
    have hx := congrArg Subtype.val (x.2 ⟨τ, Subgroup.mem_zpowers τ⟩)
    exact he.false ⟨x.1.1, hx⟩
  have hc := hp.card_modEq_card_fixedPoints (MulAction.fixedBy X σ)
  rw [Nat.card_of_isEmpty (α := MulAction.fixedPoints (Subgroup.zpowers τ)
    (MulAction.fixedBy X σ))] at hc
  exact Nat.modEq_zero_iff_dvd.mp (by simpa only [Nat.card_eq_fintype_card, fixedPointCount] using hc)

namespace BinaryActionData
variable (d : BinaryActionData G X) [FaithfulSMul G X]

/-- Every nonidentity element in the centralizer of the chosen primitive-prime element is a derangement. -/
theorem exponent_eq_zero_of_centralizer
    (p : ℕ) [Fact p.Prime] (hpdeg : p ∣ Fintype.card X)
    (hprimitive : ∀ e ≤ d.m, p ∣ 2 ^ e - 1 → e = 0 ∨ e = d.m)
    (τ : G) (hτ : orderOf τ = p) (σ : G) (hσ : σ ≠ 1) (h : Commute τ σ) :
    d.exponent σ = 0 := by
  have heτ := d.exponent_eq_zero_of_primeOrder p hpdeg hprimitive τ hτ
  have hfree : fixedPointCount G X τ = 0 := by
    have hb := d.binary τ
    simp only [heτ, pow_zero] at hb
    omega
  have hdvd := prime_dvd_fixedPointCount_of_commute τ σ p hτ hfree h
  have hbinary : 2 ^ d.exponent σ - 1 = fixedPointCount G X σ := by
    rw [d.binary]; omega
  rcases hprimitive _ (d.exponent_le σ) (hbinary ▸ hdvd) with he | he
  · exact he
  · exact (hσ ((d.exponent_eq_m_iff σ).mp he)).elim

end BinaryActionData
#print axioms prime_dvd_fixedPointCount_of_commute
#print axioms BinaryActionData.exponent_eq_zero_of_centralizer
end LambertDigits.NumberFields.Binary

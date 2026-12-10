import LambertDigits.NumberFields.Binary.GroupCentralizer

/-! # Conjugation on the elements of odd binary exponent

This finite set, rather than a hypothesized character, is used in the
odd-degree contradiction of the checked completion.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.BinaryActionData
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X)

/-- The literal subset of group elements with odd fixed-point exponent. -/
abbrev OddElements := {σ : G // Odd (d.exponent σ)}

/-- Conjugation by the chosen cyclic subgroup on the odd-exponent subset. -/
def oddConjugationAction (τ : G) : MulAction (Subgroup.zpowers τ) d.OddElements where
  smul a σ := ⟨(a : G) * σ.1 * (a : G)⁻¹, by simpa only [d.exponent_conj] using σ.2⟩
  one_smul σ := Subtype.ext (by
    change (1 : G) * σ.1 * (1 : G)⁻¹ = σ.1
    simp)
  mul_smul a b σ := Subtype.ext (by
    change ((a : G) * (b : G)) * σ.1 * ((a : G) * (b : G))⁻¹ =
      (a : G) * ((b : G) * σ.1 * (b : G)⁻¹) * (a : G)⁻¹
    group)

/-- Balance gives an exact equality of natural cardinalities. -/
theorem twice_odd_card (h : d.parityMean = 0) :
    2 * Nat.card d.OddElements = Fintype.card G := by
  have he (σ : G) : d.paritySign σ =
      (1 : ℝ) - 2 * (if Odd (d.exponent σ) then 1 else 0) := by
    rcases Nat.even_or_odd (d.exponent σ) with he | ho
    · simp [paritySign, he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
    · norm_num [paritySign, ho.neg_one_pow, ho]
  have hs : (∑ σ : G, if Odd (d.exponent σ) then (1 : ℝ) else 0) =
      (Nat.card d.OddElements : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsum : (∑ σ : G, d.paritySign σ) =
      Fintype.card G - 2 * (Nat.card d.OddElements : ℝ) := by
    simp_rw [he]
    rw [sum_sub_distrib, ← mul_sum, hs]
    simp
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [d.parityMean_eq_average, hsum] at h
  have hz : (Fintype.card G : ℝ) - 2 * Nat.card d.OddElements = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero hG)
  exact_mod_cast (by linarith : 2 * (Nat.card d.OddElements : ℝ) = Fintype.card G)

/-- With a primitive prime, the fixed odd elements under cyclic conjugation consist of one point. -/
theorem odd_fixedPoints_card [FaithfulSMul G X]
    (hm : Odd d.m) (p : ℕ) [Fact p.Prime] (hpdeg : p ∣ Fintype.card X)
    (hprimitive : ∀ e ≤ d.m, p ∣ 2 ^ e - 1 → e = 0 ∨ e = d.m)
    (τ : G) (hτ : orderOf τ = p) :
    letI := d.oddConjugationAction τ
    Nat.card (MulAction.fixedPoints (Subgroup.zpowers τ) d.OddElements) = 1 := by
  letI := d.oddConjugationAction τ
  have hone : (1 : G) ∈ {σ : G | Odd (d.exponent σ)} := hm
  let z : MulAction.fixedPoints (Subgroup.zpowers τ) d.OddElements :=
    ⟨⟨1, hone⟩, by
      intro a
      apply Subtype.ext
      change (a : G) * 1 * (a : G)⁻¹ = 1
      simp⟩
  have hz (x : MulAction.fixedPoints (Subgroup.zpowers τ) d.OddElements) : x = z := by
    have hf := congrArg Subtype.val (x.2 ⟨τ, Subgroup.mem_zpowers τ⟩)
    have hf' : τ * x.1.1 * τ⁻¹ = x.1.1 := hf
    have hc : Commute τ x.1.1 := by
      change τ * x.1.1 = x.1.1 * τ
      calc
        τ * x.1.1 = (τ * x.1.1 * τ⁻¹) * τ := by group
        _ = x.1.1 * τ := by rw [hf']
    have hx : x.1.1 = 1 := by
      by_contra hn
      have he := d.exponent_eq_zero_of_centralizer p hpdeg hprimitive τ hτ x.1.1 hn hc
      have ho := x.1.2
      simpa only [he, Nat.not_odd_zero] using ho
    exact Subtype.ext (Subtype.ext hx)
  have heq : MulAction.fixedPoints (Subgroup.zpowers τ) d.OddElements ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => z
      left_inv := fun x => (hz x).symm
      right_inv := fun x => by cases x; rfl }
  rw [Nat.card_congr heq]
  simp

/-- The actual number of odd exponents is one modulo the primitive prime. -/
theorem odd_card_modEq_one [FaithfulSMul G X]
    (hm : Odd d.m) (p : ℕ) [Fact p.Prime] (hpdeg : p ∣ Fintype.card X)
    (hprimitive : ∀ e ≤ d.m, p ∣ 2 ^ e - 1 → e = 0 ∨ e = d.m)
    (τ : G) (hτ : orderOf τ = p) : Nat.card d.OddElements ≡ 1 [MOD p] := by
  letI := d.oddConjugationAction τ
  have hp : IsPGroup p (Subgroup.zpowers τ) :=
    IsPGroup.of_card (n := 1) (by simpa only [Nat.card_zpowers, pow_one] using hτ)
  have hc := hp.card_modEq_card_fixedPoints d.OddElements
  rwa [d.odd_fixedPoints_card hm p hpdeg hprimitive τ hτ] at hc

end LambertDigits.NumberFields.Binary.BinaryActionData
#print axioms LambertDigits.NumberFields.Binary.BinaryActionData.twice_odd_card
#print axioms LambertDigits.NumberFields.Binary.BinaryActionData.odd_card_modEq_one

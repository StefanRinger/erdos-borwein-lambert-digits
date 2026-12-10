import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyFano
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyAlphabet
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit finite coupling and dimension-uniform entropy continuity

The coupling is constructed from the common mass `min (p a) (q a)` and
the product of the two residual masses. Its disagreement probability is
bounded by the literal total variation. Together with `EntropyFano` this
proves `|H(p)-H(q)| ≤ log 2 + TV(p,q) log |α|`, including distributions
with zero entries. In particular the estimate is usable when `α` grows.
-/

open Finset Real

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def couplingResidual (p q : α → ℝ) (a : α) : ℝ := p a - min (p a) (q a)

def couplingResidualMass (p q : α → ℝ) : ℝ := ∑ a, couplingResidual p q a

theorem couplingResidual_nonneg (p q : α → ℝ) (a : α) :
    0 ≤ couplingResidual p q a := sub_nonneg.mpr (min_le_left _ _)

theorem couplingResidualMass_nonneg (p q : α → ℝ) :
    0 ≤ couplingResidualMass p q :=
  sum_nonneg fun a _ => couplingResidual_nonneg p q a

theorem couplingResidualMass_eq (p q : α → ℝ) (hp : ∑ a, p a = 1) :
    couplingResidualMass p q = 1 - ∑ a, min (p a) (q a) := by
  simp only [couplingResidualMass, couplingResidual, sum_sub_distrib, hp]

theorem couplingResidualMass_comm (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    couplingResidualMass p q = couplingResidualMass q p := by
  rw [couplingResidualMass_eq p q hp, couplingResidualMass_eq q p hq]
  simp only [min_comm]

theorem couplingResidual_zero_of_mass_zero (p q : α → ℝ)
    (hm : couplingResidualMass p q = 0) (a : α) : couplingResidual p q a = 0 := by
  have hle : couplingResidual p q a ≤ couplingResidualMass p q :=
    single_le_sum (fun b _ => couplingResidual_nonneg p q b) (mem_univ a)
  exact le_antisymm (hle.trans_eq hm) (couplingResidual_nonneg p q a)

theorem couplingResidualMass_eq_finiteTV (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    couplingResidualMass p q = finiteTV p q := by
  have hscalar (a : α) : |p a - q a| = p a + q a - 2 * min (p a) (q a) := by
    by_cases h : p a ≤ q a
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := lt_of_not_ge h
      rw [min_eq_right h'.le, abs_of_nonneg (sub_nonneg.mpr h'.le)]
      ring
  rw [couplingResidualMass_eq p q hp]
  unfold finiteTV finiteL1
  simp_rw [hscalar]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hq]
  ring

/-- The common diagonal mass plus a normalized product of residuals.
Division by zero is harmless: both residuals then vanish identically. -/
def commonPartCoupling (p q : α → ℝ) (ab : α × α) : ℝ :=
  (if ab.1 = ab.2 then min (p ab.1) (q ab.1) else 0) +
    couplingResidual p q ab.1 * couplingResidual q p ab.2 / couplingResidualMass p q

theorem commonPartCoupling_nonneg (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (ab : α × α) :
    0 ≤ commonPartCoupling p q ab := by
  unfold commonPartCoupling
  apply add_nonneg
  · split_ifs
    · exact le_min (hp _) (hq _)
    · exact le_refl _
  · exact div_nonneg
      (mul_nonneg (couplingResidual_nonneg p q _) (couplingResidual_nonneg q p _))
      (couplingResidualMass_nonneg p q)

theorem commonPartCoupling_left (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (a : α) :
    ∑ b, commonPartCoupling p q (a, b) = p a := by
  simp only [commonPartCoupling, sum_add_distrib]
  rw [← sum_div, ← mul_sum]
  rw [show (∑ b, if a = b then min (p a) (q a) else 0) = min (p a) (q a) by simp]
  change min (p a) (q a) + couplingResidual p q a * couplingResidualMass q p /
      couplingResidualMass p q = p a
  rw [← couplingResidualMass_comm p q hp hq]
  by_cases hm : couplingResidualMass p q = 0
  · have hz := couplingResidual_zero_of_mass_zero p q hm a
    rw [hm, div_zero, add_zero]
    unfold couplingResidual at hz
    linarith
  · rw [mul_div_cancel_right₀ _ hm]
    unfold couplingResidual
    ring

theorem commonPartCoupling_right (p q : α → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (b : α) :
    ∑ a, commonPartCoupling p q (a, b) = q b := by
  simp only [commonPartCoupling, sum_add_distrib]
  rw [← sum_div, ← sum_mul]
  rw [show (∑ a, if a = b then min (p a) (q a) else 0) = min (p b) (q b) by simp]
  change min (p b) (q b) + couplingResidualMass p q * couplingResidual q p b /
      couplingResidualMass p q = q b
  by_cases hm : couplingResidualMass p q = 0
  · have hm' : couplingResidualMass q p = 0 := by
      rw [← couplingResidualMass_comm p q hp hq, hm]
    have hz := couplingResidual_zero_of_mass_zero q p hm' b
    rw [hm, zero_mul, zero_div, add_zero]
    unfold couplingResidual at hz
    rw [min_comm] at hz
    linarith
  · rw [mul_div_cancel_left₀ _ hm]
    unfold couplingResidual
    rw [min_comm (q b)]
    ring

def commonPartSample (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) : Sample (α × α) where
  s := univ
  w := commonPartCoupling p q
  w_nonneg := fun ab _ => commonPartCoupling_nonneg p q hp0 hq0 ab
  sum_w := by
    rw [Fintype.sum_prod_type]
    simp only [commonPartCoupling_left p q hp hq, hp]

theorem commonPartSample_law_fst (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (a : α) :
    (commonPartSample p q hp0 hq0 hp hq).law Prod.fst a = p a := by
  simp only [Sample.law, commonPartSample, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simpa only [↓reduceIte] using commonPartCoupling_left p q hp hq a
  · intro b _ hb
    simp only [hb, ↓reduceIte, sum_const_zero]
  · simp

theorem commonPartSample_law_snd (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (b : α) :
    (commonPartSample p q hp0 hq0 hp hq).law Prod.snd b = q b := by
  simp only [Sample.law, commonPartSample, sum_filter, Fintype.sum_prod_type_right]
  rw [sum_eq_single b]
  · simpa only [↓reduceIte] using commonPartCoupling_right p q hp hq b
  · intro a _ ha
    simp only [ha, ↓reduceIte, sum_const_zero]
  · simp

theorem commonPartSample_disagreement_le (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    (commonPartSample p q hp0 hq0 hp hq).disagreement Prod.fst Prod.snd ≤ finiteTV p q := by
  rw [← couplingResidualMass_eq_finiteTV p q hp hq]
  rw [Sample.disagreement_eq_sum]
  change (∑ ab : α × α, if ab.1 = ab.2 then 0 else commonPartCoupling p q ab) ≤ _
  calc
    _ ≤ ∑ ab : α × α,
        couplingResidual p q ab.1 * couplingResidual q p ab.2 / couplingResidualMass p q := by
      apply sum_le_sum
      intro ab hab
      by_cases heq : ab.1 = ab.2
      · simp only [heq, ↓reduceIte]
        exact div_nonneg
          (mul_nonneg (couplingResidual_nonneg p q _) (couplingResidual_nonneg q p _))
          (couplingResidualMass_nonneg p q)
      · simp [heq, commonPartCoupling]
    _ = couplingResidualMass p q * couplingResidualMass q p / couplingResidualMass p q := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_div, ← mul_sum, ← sum_mul]
      rfl
    _ = couplingResidualMass p q := by
      rw [← couplingResidualMass_comm p q hp hq]
      by_cases hm : couplingResidualMass p q = 0
      · simp [hm]
      · exact mul_div_cancel_right₀ _ hm

/-- Dimension-uniform quantitative entropy continuity. This statement can
be specialized separately at every scale to `Fin (B^L)`. -/
theorem abs_finiteEntropy_sub_le_finiteTV [Nonempty α] (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    |finiteEntropy p - finiteEntropy q| ≤ log 2 + finiteTV p q * log (Fintype.card α) := by
  let S := commonPartSample p q hp0 hq0 hp hq
  have h := S.abs_H_sub_le_of_disagreement_le Prod.fst Prod.snd
    (commonPartSample_disagreement_le p q hp0 hq0 hp hq)
  have hleft : S.H Prod.fst = finiteEntropy p := by
    rw [S.H_eq_finiteEntropy]
    congr 1
    funext a
    exact commonPartSample_law_fst p q hp0 hq0 hp hq a
  have hright : S.H Prod.snd = finiteEntropy q := by
    rw [S.H_eq_finiteEntropy]
    congr 1
    funext a
    exact commonPartSample_law_snd p q hp0 hq0 hp hq a
  rwa [hleft, hright] at h

end
end LambertDigits.Digits.Foundation.EntropyTransfer

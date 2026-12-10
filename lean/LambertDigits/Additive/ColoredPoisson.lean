import LambertDigits.Additive.ColoredCounts
import LambertDigits.Additive.ColoredPoissonCore

/-! # The weighted colour-Poisson law and its genuine maximal atom bound -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
weighted Poisson law at one offset, including all colour classes. -/
def weightedColorPoissonLaw (w : ℕ → ℕ) (C : ℕ) (P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) : DiscreteDistribution ℕ :=
  (productLaw (fun b : Fin (C + 1) =>
    poissonDistribution (colorMean P (valueColor w C P hC) b)
      (color_mean_nonneg P (valueColor w C P hC) b))).image
    (fun z => ∑ b : Fin (C + 1), b.val * z b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an actual
positive colour carries at least one C-th of the active window mean. -/
theorem positiveColorLargeMean (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C)
    (P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (hactive : ∀ p ∈ P, w p ≠ 0) :
    ∃ b : Fin (C + 1), 0 < b.val ∧
      mean P / (C : ℝ) ≤ colorMean P (valueColor w C P hC) b := by
  let μ := fun b : Fin (C + 1) => colorMean P (valueColor w C P hC) b
  have hsum : (∑ b : Fin C, μ b.succ) = mean P := by
    have h := colorMeansTotal w C P hC
    rw [Fin.sum_univ_succ, zeroColorMean w C P hC hactive, zero_add] at h
    exact h
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin C))
    (fun b => μ b.succ) ⟨⟨0, hCpos⟩, mem_univ _⟩
  refine ⟨b.succ, by simp, ?_⟩
  apply (div_le_iff₀ (show (0 : ℝ) < C from Nat.cast_pos.mpr hCpos)).2
  calc
    mean P = ∑ b : Fin C, μ b.succ := hsum.symm
    _ ≤ ∑ _j : Fin C, μ b.succ := sum_le_sum (fun j hj => hmax j hj)
    _ = μ b.succ * C := by simp [mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the weighted
sum has a uniform atom cap obtained by one positive colour of large mean. -/
theorem weightedColorPoissonAtomLe (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C)
    (P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (hactive : ∀ p ∈ P, w p ≠ 0)
    (hmean : 2 * (C : ℝ) ≤ mean P) (y : ℕ) :
    (weightedColorPoissonLaw w C P hC).mass y ≤
      2 / Real.sqrt (mean P / (C : ℝ)) := by
  obtain ⟨b, hb, hlarge⟩ := positiveColorLargeMean w C hCpos P hC hactive
  have hCposR : (0 : ℝ) < C := Nat.cast_pos.mpr hCpos
  have hratio : (2 : ℝ) ≤ mean P / C := (le_div_iff₀ hCposR).2 hmean
  have hmu : 2 ≤ colorMean P (valueColor w C P hC) b := hratio.trans hlarge
  have hatom := weightedProductAtomLe
    (fun b : Fin (C + 1) =>
      poissonDistribution (colorMean P (valueColor w C P hC) b)
        (color_mean_nonneg P (valueColor w C P hC) b))
    (fun b => b.val) b hb (fun n => poisson_mass_le_two_div_sqrt hmu n) y
  exact hatom.trans (div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hlarge))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the explicit
O_C(mu_act^(-1/2)) version of the genuine weighted Poisson atom cap. -/
theorem weightedColorPoissonAtomLeNormalized
    (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C)
    (P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (hactive : ∀ p ∈ P, w p ≠ 0)
    (hmean : 2 * (C : ℝ) ≤ mean P) (y : ℕ) :
    (weightedColorPoissonLaw w C P hC).mass y ≤
      2 * Real.sqrt (C : ℝ) / Real.sqrt (mean P) := by
  have hμ : 0 ≤ mean P := le_trans (by positivity) hmean
  simpa only [Real.sqrt_div hμ, div_div_eq_mul_div] using
    weightedColorPoissonAtomLe w C hCpos P hC hactive hmean y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), collapsing
the full colour field preserves independence between every actual offset. -/
theorem collapsePoissonProduct (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) :
    (colorPoissonLaw T P (valueColor w C P hC)).image (collapseColors C T) =
      productLaw (fun _t : Offset T => weightedColorPoissonLaw w C P hC) :=
  weightedProductRows
    (fun (_t : Offset T) (b : Fin (C + 1)) =>
      poissonDistribution (colorMean P (valueColor w C P hC) b)
        (color_mean_nonneg P (valueColor w C P hC) b))
    (fun b => b.val)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full
Poisson marginal of the actual arithmetic-colour coupling. -/
theorem coloredCouplingPoissonLaw (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    K.law.image Prod.snd = colorPoissonLaw T P (valueColor w C P hC) := by
  apply ext_mass
  intro z
  rw [image_snd_mass]
  exact K.poisson_marginal z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine
weighted model vector has its entire product law under the same coupling. -/
theorem coloredCouplingWeightedLaw (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    K.law.image (fun nz => collapseColors C T nz.2) =
      productLaw (fun _t : Offset T => weightedColorPoissonLaw w C P hC) := by
  rw [← image_composition, coloredCouplingPoissonLaw]
  exact collapsePoissonProduct w C T P hC

end LambertDigits.Additive

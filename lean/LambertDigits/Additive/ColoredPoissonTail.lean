import LambertDigits.Additive.ColoredPoisson
import LambertDigits.Arithmetic.Model.PoissonMoment

/-! # The genuine weighted Poisson upper tail at each offset

The one full colour coupling is retained.  The unweighted sum of its
colour coordinates is exactly Poisson with the total active window mean.
The existing two-power Poisson moment bounds its weighted upper tail.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each actual
weighted colour sum is at most C times its full unweighted colour count. -/
theorem collapseColorsLeTotal (C : ℕ) (T : Finset ℕ)
    (z : Offset T × Fin (C + 1) → ℕ) (t : Offset T) :
    collapseColors C T z t ≤ C * ∑ b : Fin (C + 1), z (t, b) := by
  unfold collapseColors
  calc
    _ ≤ ∑ b : Fin (C + 1), C * z (t, b) :=
      sum_le_sum (fun b _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b.isLt))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine
colour row at a fixed offset has exactly its product Poisson law. -/
theorem coloredCouplingRowLaw (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) (t : Offset T) :
    K.law.image (fun nz b => nz.2 (t, b)) =
      productLaw (fun b : Fin (C + 1) =>
        poissonDistribution (colorMean P (valueColor w C P hC) b)
          (color_mean_nonneg P (valueColor w C P hC) b)) := by
  calc
    _ = ((K.law.image Prod.snd).image (fun z i b => z (i, b))).image
        (fun rows => rows t) := by
      rw [image_composition, image_composition]
    _ = ((colorPoissonLaw T P (valueColor w C P hC)).image
        (fun z i b => z (i, b))).image (fun rows => rows t) := by
      rw [coloredCouplingPoissonLaw]
    _ = _ := by
      unfold colorPoissonLaw
      exact (congrArg
        (fun L : DiscreteDistribution (Offset T → Fin (C + 1) → ℕ) =>
          L.image (fun rows => rows t))
        (productLawCurry (fun (_t : Offset T) (b : Fin (C + 1)) =>
          poissonDistribution (colorMean P (valueColor w C P hC) b)
            (color_mean_nonneg P (valueColor w C P hC) b)))).trans
        (product_law_image_coordinate _ t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the total
colour count has Poisson law with the true sum of all colour means. -/
theorem coloredCouplingTotalLaw (w : ℕ → ℕ) (C : ℕ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) (t : Offset T) :
    K.law.image (fun nz => ∑ b : Fin (C + 1), nz.2 (t, b)) =
      poissonDistribution (mean P) (mean_nonneg P) := by
  calc
    _ = (K.law.image (fun nz b => nz.2 (t, b))).image
        (fun row => ∑ b : Fin (C + 1), row b) := by rw [image_composition]
    _ = _ := by
      rw [coloredCouplingRowLaw, LambertDigits.Arithmetic.Model.ModelPoisson.poisson_product_sum]
      apply ext_mass
      intro j
      change PaperParameter.poissonMass
        (∑ b : Fin (C + 1), colorMean P (valueColor w C P hC) b) j =
        PaperParameter.poissonMass (mean P) j
      rw [colorMeansTotal]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
joint coupling has the usual Poisson upper-tail bound at each weighted offset. -/
theorem coloredPoissonTailLe (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C)
    (T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (t : Offset T) (cut : ℕ) :
    K.law.eventMass (fun nz => cut < collapseColors C T nz.2 t) ≤
      Real.exp (mean P) / (2 : ℝ) ^ (cut / C) := by
  calc
    _ ≤ K.law.eventMass (fun nz => cut / C < ∑ b : Fin (C + 1), nz.2 (t, b)) := by
      apply event_mass_mono
      intro nz hnz
      apply (Nat.div_lt_iff_lt_mul hCpos).2
      simpa only [Nat.mul_comm] using hnz.trans_le (collapseColorsLeTotal C T nz.2 t)
    _ = (poissonDistribution (mean P) (mean_nonneg P)).eventMass
        (fun j => cut / C < j) := by
      rw [← event_mass_image K.law
        (fun nz => ∑ b : Fin (C + 1), nz.2 (t, b))]
      rw [coloredCouplingTotalLaw]
    _ ≤ _ := by
      simpa only [DiscreteDistribution.eventMass, poissonDistribution] using
        poisson_tail_le (mean_nonneg P) (cut / C)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a true
Poisson mean at most 2ξ and an integer cut at least 6ξ give exp(-ξ). -/
theorem coloredPoissonTailRateLeExp {μ ξ : ℝ} {cut C : ℕ}
    (hμ : μ ≤ 2 * ξ) (hcut : 6 * ξ ≤ ((cut / C : ℕ) : ℝ)) :
    Real.exp μ / (2 : ℝ) ^ (cut / C) ≤ Real.exp (-ξ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (cut / C))
  have hpow : (2 : ℝ) ^ (cut / C) =
      Real.exp (((cut / C : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
weighted model tail at any single incidence offset costs at most exp(-ξ). -/
theorem coloredPoissonTailExpBound (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C)
    (T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (t : Offset T) (cut : ℕ) (hμ : mean P ≤ 2 * ξ)
    (hcut : 6 * ξ ≤ ((cut / C : ℕ) : ℝ)) :
    K.law.eventMass (fun nz => cut < collapseColors C T nz.2 t) ≤
      Real.exp (-ξ) :=
  (coloredPoissonTailLe w C hCpos T P hC K t cut).trans
    (coloredPoissonTailRateLeExp hμ hcut)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), summing
the true model-tail loss per incidence costs only the incidence weights. -/
theorem coloredPoissonTailWeightedSum {I : Type} (S : Finset I)
    (weight : I → ℝ) (hweight : ∀ i ∈ S, 0 ≤ weight i)
    (w : ℕ → ℕ) (C : ℕ) (hCpos : 0 < C) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (offset : I → Offset T) (cut : ℕ) (hμ : mean P ≤ 2 * ξ)
    (hcut : 6 * ξ ≤ ((cut / C : ℕ) : ℝ)) :
    (∑ i ∈ S, weight i * K.law.eventMass
      (fun nz => cut < collapseColors C T nz.2 (offset i))) ≤
      (∑ i ∈ S, weight i) * Real.exp (-ξ) := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (coloredPoissonTailExpBound w C hCpos T P hC K (offset i) cut hμ hcut)
    (hweight i hi)

end LambertDigits.Additive

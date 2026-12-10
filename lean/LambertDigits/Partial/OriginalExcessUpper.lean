import LambertDigits.Partial.OriginalCollisionUpper
import LambertDigits.Pairs.Arithmetic.PairConditions

/-! # Exact positive-excess closure for original classes

The low and high inputs are genuine separate analytic contributions.
The large-gap term is discharged by the original exponent moment bound.
The final dilation average uses all literal real scales and original
unit classes. This module does not claim that its low or high inputs
have already been discharged.
-/

noncomputable section
open Filter Finset LambertDigits.Collision LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), later upper bounds for
all original classes make the sum of their positive excesses vanish.
-/
theorem originalPointExcessTendstoOfClassUpper (r R : ℕ)
    (hupper : ∀ γ ∈ d.unitClasses r R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u : ℝ in atTop,
        d.collision r R γ u ≤ d.collisionConstant r R γ + ε) :
    Tendsto (d.pointExcess r R) atTop (𝓝 0) := by
  have hlim (γ : ℕ) (hγ : γ ∈ d.unitClasses r R) :
      Tendsto (fun u => max 0 (d.collision r R γ u - d.collisionConstant r R γ))
        atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall (fun u => ha.trans_le (le_max_left _ _))
    · intro a ha
      filter_upwards [hupper γ hγ (a / 2) (by linarith)] with u hu
      exact max_lt ha (by linarith)
  have hh := tendsto_finset_sum (d.unitClasses r R) (fun γ hγ => hlim γ hγ)
  change Tendsto (fun u => ∑ γ ∈ d.unitClasses r R,
    max 0 (d.collision r R γ u - d.collisionConstant r R γ)) atTop (𝓝 0)
  simpa only [sum_const_zero] using hh

/-- Paper: cor:res-natural-conditional (Corollary 3.10) and
thm:res-partial (Theorem 3.19(ii)), the literal full dilation average
preserves a vanishing original positive excess at every real scale.
-/
theorem originalPaperExcessTendstoOfPointExcess (r R : ℕ)
    (hpoint : Tendsto (d.pointExcess r R) atTop (𝓝 0)) :
    Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (hpoint.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  filter_upwards [eventually_ge_atTop (max 1 Y₀)] with Y hY
  have hYpos : 0 < Y := by linarith [(le_max_left (1 : ℝ) Y₀).trans hY]
  have hM : (0 : ℝ) < PaperArray.M Y (1 / 2) := by
    exact_mod_cast PaperArray.M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hb : d.paperExcess r R Y ≤ ε / 2 := by
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ _a ∈ PaperArray.words Y (1 / 2), ε / 2 := by
        apply sum_le_sum
        intro a ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
        have haD : (a : ℝ) ≤ PaperParameter.D Y := by
          exact_mod_cast dilations_le ha
        have hYu : Y ≤ (PaperParameter.D Y : ℝ) * Y / a := by
          apply (le_div_iff₀ ha0).mpr
          nlinarith
        exact (hY₀ _ (((le_max_right (1 : ℝ) Y₀).trans hY).trans hYu)).le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, PaperArray.M]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (d.paperExcess_nonneg r R Y)]
  linarith

/-- Paper: thm:res-partial (Theorem 3.19(ii)), all literal original
class upper bounds imply exactly the paper's positive-excess condition.
-/
theorem originalPaperExcessTendstoOfClassUpper (r R : ℕ)
    (hupper : ∀ γ ∈ d.unitClasses r R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u : ℝ in atTop,
        d.collision r R γ u ≤ d.collisionConstant r R γ + ε) :
    Tendsto (d.paperExcess r R) atTop (𝓝 0) :=
  originalPaperExcessTendstoOfPointExcess d r R
    (originalPointExcessTendstoOfClassUpper d r R hupper)

/-- Paper: eq:res-pair-fourier, eq:res-high-bound and eq:res-kernel
(Equations C.7--the corresponding statement; Theorem), the true low and high estimates
close the original collision upper bound; the far estimate is proved.
-/
theorem originalCollisionUpperOfLowHigh {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        (originalArcLowContribution d r R γ X u).re ≤ d.collisionConstant r R γ + ε)
    (hhigh : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖originalArcHighContribution d r R γ X u‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop,
      d.collision r R γ u ≤ d.collisionConstant r R γ + ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hlow (ε / 3) hε3, hhigh (ε / 3) hε3,
    originalFarMeanUniform d hr (ε / 3) hε3, eventually_ge_atTop (1 : ℝ),
    L₀_tendsto.eventually_ge_atTop 4] with u hlo hhi hfar hu hL
  have hu0 : 0 ≤ u := by linarith
  have huinner : u ∈ Set.Icc (Real.sqrt u) u :=
    ⟨(Real.sqrt_le_iff).mpr ⟨hu0, by nlinarith⟩, le_rfl⟩
  have hbound := originalCollisionLeModelAndErrors d r R γ hL hu0
    (hlo u huinner) (hhi u huinner) (hfar u huinner)
  linarith

/-- Paper: thm:res-partial (Theorem 3.19(ii)), separate genuine
original low and high estimates imply the exact original paper excess.
No proxy class, rounded scale or assumed collision bound enters.
-/
theorem originalPaperExcessTendstoOfLowHigh {r : ℕ} (hr : 0 < r) (R : ℕ)
    (hlow : ∀ γ ∈ d.unitClasses r R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        (originalArcLowContribution d r R γ X u).re ≤ d.collisionConstant r R γ + ε)
    (hhigh : ∀ γ ∈ d.unitClasses r R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖originalArcHighContribution d r R γ X u‖ ≤ ε) :
    Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  apply originalPaperExcessTendstoOfClassUpper d r R
  intro γ hγ
  exact originalCollisionUpperOfLowHigh d hr R γ (hlow γ hγ) (hhigh γ hγ)

end LambertDigits.Partial

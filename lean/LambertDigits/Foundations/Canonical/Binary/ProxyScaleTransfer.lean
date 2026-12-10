import LambertDigits.Foundations.Canonical.Collision.ScalesIntegral
import LambertDigits.Collision.Foundations

/-!
# One common full logarithmic scale set for finite class errors

The actual arithmetic error for each class supplies a measurable,
nonnegative, locally weighted-integrable function with vanishing logarithmic
mean. Finite summation is performed inside the genuine integral before the
existing dilation transfer and common-scale selection are applied. An outer
natural index permits all fixed cutoffs and finite windows to share one set.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology ENNReal

namespace LambertDigits.Binary.ProxyScaleTransfer
open LambertDigits.Collision

/-- Exact finite linearity in the paper's logarithmic integral, with the
actual integrability assumptions retained. -/
theorem logarithmic_mean_finite_sum {A : Type*} [Fintype A]
    (G : A → ℝ → ℝ)
    (hi : ∀ a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G a u / u) (Set.Icc x y))
    {X : ℝ} (hX : 1 ≤ X) :
    logarithmicMean (fun u => ∑ a, G a u) X =
      ∑ a, logarithmicMean (G a) X := by
  unfold logarithmicMean
  simp_rw [sum_div]
  rw [integral_finsetSum univ (fun a _ => hi a _ _ (Real.one_le_sqrt.mpr hX)), sum_div]

theorem finite_sum_weighted_integrable {A : Type*} [Fintype A]
    (G : A → ℝ → ℝ)
    (hi : ∀ a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G a u / u) (Set.Icc x y))
    (x y : ℝ) (hx : 1 ≤ x) :
    IntegrableOn (fun u => (∑ a, G a u) / u) (Set.Icc x y) := by
  simp only [sum_div]
  exact integrable_finsetSum univ (fun a _ => hi a x y hx)

theorem logarithmic_mean_finite_sum_tendsto {A : Type*} [Fintype A]
    (G : A → ℝ → ℝ)
    (hi : ∀ a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G a u / u) (Set.Icc x y))
    (hlim : ∀ a, Tendsto (logarithmicMean (G a)) atTop (𝓝 0)) :
    Tendsto (logarithmicMean (fun u => ∑ a, G a u)) atTop (𝓝 0) := by
  have hs : Tendsto (fun X => ∑ a, logarithmicMean (G a) X) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun a _ => hlim a)
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact (logarithmic_mean_finite_sum G hi hX).symm

/-- The finite class sum satisfies the exact window hypothesis of the
existing common-scale theorem after the full dilation average. -/
theorem finiteClass_dilation_window_tendsto {A : Type*} [Fintype A]
    (G : A → ℝ → ℝ)
    (hm : ∀ a, Measurable (G a)) (h0 : ∀ a u, 0 ≤ G a u)
    (hi : ∀ a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G a u / u) (Set.Icc x y))
    (hlim : ∀ a, Tendsto (logarithmicMean (G a)) atTop (𝓝 0)) :
    Tendsto (LambertDigits.Probability.logScalesWindowMean
      (dilationMean (fun u => ∑ a, G a u))) atTop (𝓝 0) := by
  exact dilation_mean_window_tendsto_of_real
    (Finset.measurable_sum univ (fun a _ => hm a))
    (fun u => sum_nonneg (fun a _ => h0 a u))
    (finite_sum_weighted_integrable G hi)
    (logarithmic_mean_finite_sum_tendsto G hi hlim)

/-- Countably many finite class families are handled by one diagonal
selection. No intersection of separately chosen good-scale sets is used. -/
theorem common_finiteClass_dilation_scales {A : ℕ → Type*} [∀ R, Fintype (A R)]
    (G : ∀ R, A R → ℝ → ℝ)
    (hm : ∀ R a, Measurable (G R a)) (h0 : ∀ R a u, 0 ≤ G R a u)
    (hi : ∀ R a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G R a u / u) (Set.Icc x y))
    (hlim : ∀ R a, Tendsto (logarithmicMean (G R a)) atTop (𝓝 0)) :
    ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
      ∀ R, Tendsto (dilationMean (fun u => ∑ a, G R a u))
        (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  have hFm (R : ℕ) : Measurable (dilationMean (fun u => ∑ a, G R a u)) :=
    measurable_dilation_mean (Finset.measurable_sum univ (fun a _ => hm R a))
  have hF0 (R : ℕ) (Y : ℝ) : 0 ≤ dilationMean (fun u => ∑ a, G R a u) Y :=
    dilation_mean_nonneg (fun u => sum_nonneg (fun a _ => h0 R a u)) Y
  apply common_logFull_scales hFm hF0
  apply (LambertDigits.Probability.log_scales_paper_small_iff hFm hF0).mpr
  intro R
  exact finiteClass_dilation_window_tendsto (G R) (hm R) (h0 R) (hi R) (hlim R)

/-- A single fixed finite label family, in the same common scale convention. -/
theorem finiteClass_dilation_scales {A : Type*} [Fintype A]
    (G : A → ℝ → ℝ)
    (hm : ∀ a, Measurable (G a)) (h0 : ∀ a u, 0 ≤ G a u)
    (hi : ∀ a (x y : ℝ), 1 ≤ x →
      IntegrableOn (fun u => G a u / u) (Set.Icc x y))
    (hlim : ∀ a, Tendsto (logarithmicMean (G a)) atTop (𝓝 0)) :
    ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
      Tendsto (dilationMean (fun u => ∑ a, G a u)) (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  obtain ⟨𝒴, hY, hYlim⟩ := common_finiteClass_dilation_scales
    (A := fun _ : ℕ => A) (fun _ => G) (fun _ => hm) (fun _ => h0)
    (fun _ => hi) (fun _ => hlim)
  exact ⟨𝒴, hY, hYlim 0⟩

#print axioms logarithmic_mean_finite_sum
#print axioms common_finiteClass_dilation_scales
#print axioms finiteClass_dilation_scales

end LambertDigits.Binary.ProxyScaleTransfer

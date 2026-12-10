module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Correlation.Scale

def smallSourceIntervals (G : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ U V : ℝ, Real.sqrt X ≤ U → U ≤ V → V ≤ X →
      |∫ u in Set.Icc U V, G u / u| ≤ ε * Real.log X

theorem source_intervals_from_high {G : ℝ → ℝ} {high : ℝ → ℝ → ℂ}
    (hInv : ∀ {U V : ℝ}, 0 < U → IntegrableOn (fun u => (1 : ℝ) / u) (Set.Icc U V))
    (hLog : ∀ {U V : ℝ}, 0 < U → U ≤ V →
      ∫ u in Set.Icc U V, (1 : ℝ) / u = Real.log (V / U))
    (hG : ∀ {U V : ℝ}, 1 ≤ U → IntegrableOn (fun u => G u / u) (Set.Icc U V))
    (hhi : ∀ {X : ℝ}, 1 ≤ X → IntegrableOn (fun u => high X u / (u : ℂ)) (Set.Icc (Real.sqrt X) X))
    (hrest : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X → |G u - (high X u).re| ≤ ε)
    (hsigned : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ U V : ℝ, Real.sqrt X ≤ U → U ≤ V → V ≤ X →
        ‖∫ u in Set.Icc U V, high X u / (u : ℂ)‖ ≤ ε * Real.log X) :
    smallSourceIntervals G := by
  intro ε hε
  filter_upwards [hrest (ε / 2) (by positivity), hsigned (ε / 2) (by positivity),
    eventually_gt_atTop (1 : ℝ)] with X hrest hsigned hX
  intro U V hU hUV hV
  have hU1 := (Real.one_le_sqrt.mpr hX.le).trans hU
  have hU0 : 0 < U := by linarith
  have hV0 := hU0.trans_le hUV
  have hhiU : IntegrableOn (fun u => high X u / (u : ℂ)) (Set.Icc U V) :=
    (hhi hX.le).mono_set (Set.Icc_subset_Icc hU hV)
  have hre : IntegrableOn (fun u => (high X u).re / u) (Set.Icc U V) := by
    have hir := hhiU.re
    change IntegrableOn (fun u => (high X u / (u : ℂ)).re) (Set.Icc U V) at hir
    simpa only [Complex.div_ofReal_re] using hir
  have hIntegralRe : (∫ u in Set.Icc U V, (high X u).re / u) =
      (∫ u in Set.Icc U V, high X u / (u : ℂ)).re := by
    have he := integral_re hhiU
    change (∫ u in Set.Icc U V, (high X u / (u : ℂ)).re) =
      (∫ u in Set.Icc U V, high X u / (u : ℂ)).re at he
    simpa only [Complex.div_ofReal_re] using he
  have hbound : |(∫ u in Set.Icc U V, G u / u) -
      ∫ u in Set.Icc U V, (high X u).re / u| ≤ (ε / 2) * Real.log X := by
    rw [← integral_sub (hG hU1) hre, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hp : ∀ᵐ u ∂volume.restrict (Set.Icc U V),
        ‖G u / u - (high X u).re / u‖ ≤ (ε / 2) * (1 / u) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hu0 := hU0.trans_le hu.1
      rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0,
        mul_one_div]
      exact div_le_div_of_nonneg_right (hrest u (hU.trans hu.1) (hu.2.trans hV)) hu0.le
    calc
      _ ≤ ∫ u in Set.Icc U V, (ε / 2) * ((1 : ℝ) / u) :=
        integral_mono_ae ((hG hU1).sub hre).norm ((hInv hU0).const_mul _) hp
      _ = (ε / 2) * Real.log (V / U) := by rw [integral_const_mul, hLog hU0 hUV]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.log_le_log (div_pos hV0 hU0) ((div_le_self hV0.le hU1).trans hV)
  have hh : |∫ u in Set.Icc U V, (high X u).re / u| ≤ (ε / 2) * Real.log X := by
    rw [hIntegralRe]
    exact (Complex.abs_re_le_norm _).trans (hsigned U V hU hUV hV)
  have htri := abs_add_le ((∫ u in Set.Icc U V, G u / u) -
    ∫ u in Set.Icc U V, (high X u).re / u) (∫ u in Set.Icc U V, (high X u).re / u)
  rw [sub_add_cancel] at htri
  linarith

theorem real_distance_to_high (a c : ℝ) (low high : ℂ) :
    |a - c - high.re| ≤ ‖(a : ℂ) - (low + high)‖ + ‖low - (c : ℂ)‖ := by
  have heq : a - c - high.re = (((a : ℂ) - (low + high)) + (low - (c : ℂ))).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    ring
  rw [heq]
  exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)

#check @smallSourceIntervals
#check @source_intervals_from_high
#check @real_distance_to_high
#print axioms smallSourceIntervals
#print axioms source_intervals_from_high
#print axioms real_distance_to_high
end LambertDigits.Correlation.Scale

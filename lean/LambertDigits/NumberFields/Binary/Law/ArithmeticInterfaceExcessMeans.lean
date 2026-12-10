import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.PairConditions
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceCollisionLower

/-! # The original Ex_R controls the actual class means -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem collisionMean_le_center_add_paperExcess (r R γ : ℕ)
    (hγ : γ ∈ d.unitClasses r R) (Y : ℝ) :
    d.collisionMean r R γ (1 / 2) Y ≤ d.collisionConstant r R γ + d.paperExcess r R Y := by
  have hpoint (u : ℝ) : d.collision r R γ u ≤ d.collisionConstant r R γ + d.pointExcess r R u := by
    have hs : max 0 (d.collision r R γ u - d.collisionConstant r R γ) ≤ d.pointExcess r R u := by
      unfold pointExcess
      exact single_le_sum (fun a ha => le_max_left 0
        (d.collision r R a u - d.collisionConstant r R a)) hγ
    have hh := le_max_right 0 (d.collision r R γ u - d.collisionConstant r R γ)
    linarith
  have hh := sum_le_sum (s := words Y (1 / 2))
    (fun a ha => hpoint ((D Y : ℝ) * Y / a))
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hh hM.le
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, add_div] at hdiv
  have hc : (words Y (1 / 2)).card = M Y (1 / 2) := rfl
  rw [hc, mul_div_cancel_left₀ _ hM.ne'] at hdiv
  exact hdiv

/-- The paper's original aggregated positive excess suffices for each
actual class mean, on any prescribed scale filter. -/
theorem collisionMean_tendsto_of_paperExcess (r R γ : ℕ) (hr : 0 < r)
    (hγ : γ ∈ d.unitClasses r R) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0)) :
    Tendsto (d.collisionMean r R γ (1 / 2)) l (𝓝 (d.collisionConstant r R γ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(d.collisionMean_lower r R γ hr (1 / 2) (by norm_num) le_rfl
      (ε / 2) (by positivity)).filter_mono hl,
    hex.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))]
    with Y hlow hexY
  have hupp := d.collisionMean_le_center_add_paperExcess r R γ hγ Y
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

theorem sum_collisionMean_tendsto_of_paperExcess (r R : ℕ) (hr : 0 < r)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0)) :
    Tendsto (fun Y => ∑ γ ∈ d.unitClasses r R, d.collisionMean r R γ (1 / 2) Y)
      l (𝓝 (d.totalCollisionConstant r R)) :=
  tendsto_finset_sum (d.unitClasses r R)
    (fun γ hγ => d.collisionMean_tendsto_of_paperExcess r R γ hr hγ hl hex)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData

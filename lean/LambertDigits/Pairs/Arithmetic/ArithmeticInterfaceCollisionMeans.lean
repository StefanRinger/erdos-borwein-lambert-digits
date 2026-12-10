

import LambertDigits.NumberFields.Galois.ResonanceCollisionModel
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfacePairClosure

/-! # Lower bound for the actual dilation mean -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField PartiallyActiveClassField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The factor tending to two is divided out before taking limits. In
particular no a priori boundedness of the collision statistic is used. -/
theorem collisionMean_lower (r R γ : ℕ) (hr : 0 < r)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      d.collisionConstant r R γ - ε ≤ d.collisionMean r R γ η Y := by
  let C := max ⌈d.C⌉₊ (2 * t)
  have hC : d.C ≤ (C : ℝ) := (Nat.le_ceil d.C).trans
    (by exact_mod_cast le_max_left ⌈d.C⌉₊ (2 * t))
  have htC : 2 * t ≤ C := le_max_right _ _
  obtain ⟨hA, he, hupper⟩ := actual_pair_transfer d r C R γ hr hC η hη hηhalf
  obtain ⟨Y₀, hY₀, hK⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  have hquot : Tendsto (fun Y =>
      (2 * d.collisionConstant r R γ - ε / 2 - pairError d C η Y) /
        pairFactor C η Y) atTop (𝓝 (d.collisionConstant r R γ - ε / 4)) := by
    have hh := ((tendsto_const_nhds (x := 2 * d.collisionConstant r R γ - ε / 2)).sub he).div
      hA (by norm_num)
    have hvalue : (2 * d.collisionConstant r R γ - ε / 2 - 0) / 2 =
        d.collisionConstant r R γ - ε / 4 := by ring
    rw [hvalue] at hh
    exact hh
  filter_upwards [model_pair_lower_eventually d r C R γ hr hC htC η hη hηhalf
      (ε / 2) (by positivity), hupper,
    hA.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    hquot.eventually (lt_mem_nhds (show d.collisionConstant r R γ - ε <
      d.collisionConstant r R γ - ε / 4 by linarith)),
    eventually_ge_atTop Y₀] with Y hlower hupper hApos hq hY
  let K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s :=
    fun s => Classical.choice (hK Y hY s)
  have hmodel := (hlower K).trans (hupper K)
  have hquotle :
      (2 * d.collisionConstant r R γ - ε / 2 - pairError d C η Y) /
        pairFactor C η Y ≤ d.collisionMean r R γ η Y := by
    apply (div_le_iff₀ hApos).mpr
    linarith
  exact hq.le.trans hquotle

#print axioms collisionMean_lower
end LambertDigits.NumberFields.Galois.PartiallyActiveData

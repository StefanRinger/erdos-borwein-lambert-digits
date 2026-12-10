import LambertDigits.Additive.TameWindows
import LambertDigits.Additive.TruncationBounds
import LambertDigits.Additive.Model.Truncation

/-! # Removing the truncation in the natural additive window law -/

noncomputable section
open Filter LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), every finite actual
count window has the Poisson law at every real scale, with no restriction
on the nonnegative values at higher prime powers. -/
theorem additiveWindows (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) :
    windowPoissonOn (LambertDigits.Additive.Model.H w) Set.univ := by
  intro R hR theta
  change Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f w R theta))
    (atTop ⊓ 𝓟 Set.univ) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta))
  simp only [Filter.principal_univ, inf_top_eq]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P, hP, k, hk, hDelta⟩ :=
    LambertDigits.Binary.exists_badTypeError_lt
      (ε := ε / (48 * ((R : ℝ) + 1))) (by positivity) 2 1
  have hcut : Tendsto
      (LambertDigits.Digits.Laws.scaleMean (test_f (truncation w P k) R theta)) atTop
      (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) := by
    have h := tameWindows hAS (truncation_class hw P hk) (truncation_tame w P k)
    have hc := h R hR theta
    change Tendsto (LambertDigits.Digits.Laws.scaleMean (test_f (truncation w P k) R theta))
      (atTop ⊓ 𝓟 Set.univ) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) at hc
    simpa only [Filter.principal_univ, inf_top_eq] using hc
  filter_upwards [(Metric.tendsto_nhds.mp hcut) (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (R : ℝ)]
      with Y hcutY hY hRY
  have hbound := truncationWindowMeanUniformBound w (truncation w P k) P k R
    (fun n hn hgood => truncation_eq_of_not_wild hw P k hn hgood) theta hY hRY
  have hDelta0 : 0 ≤ Delta P k := LambertDigits.Binary.badTypeError_nonneg P k
  have hRDelta : 0 ≤ (R : ℝ) * Delta P k := mul_nonneg (Nat.cast_nonneg _) hDelta0
  have hbudget : Delta P k * (48 * ((R : ℝ) + 1)) < ε :=
    (lt_div_iff₀ (by positivity : 0 < 48 * ((R : ℝ) + 1))).mp hDelta
  have hsmall : 12 * (R : ℝ) * Delta P k < ε / 2 := by
    nlinarith
  have hdist : dist (LambertDigits.Digits.Laws.scaleMean (test_f w R theta) Y)
      (LambertDigits.Digits.Laws.scaleMean (test_f (truncation w P k) R theta) Y) < ε / 2 := by
    simpa only [dist_eq_norm] using hbound.trans_lt hsmall
  calc
    dist (LambertDigits.Digits.Laws.scaleMean (test_f w R theta) Y) (LambertDigits.Digits.Laws.poissonMinus R theta) ≤
        dist (LambertDigits.Digits.Laws.scaleMean (test_f w R theta) Y)
            (LambertDigits.Digits.Laws.scaleMean (test_f (truncation w P k) R theta) Y) +
          dist (LambertDigits.Digits.Laws.scaleMean (test_f (truncation w P k) R theta) Y)
            (LambertDigits.Digits.Laws.poissonMinus R theta) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist hcutY
    _ = ε := by ring

end LambertDigits.Additive

#check @LambertDigits.Additive.additiveWindows
#print axioms LambertDigits.Additive.additiveWindows

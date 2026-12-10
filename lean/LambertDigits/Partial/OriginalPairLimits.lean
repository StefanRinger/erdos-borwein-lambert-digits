import LambertDigits.Partial.OriginalExcessUpper
import LambertDigits.Pairs.Arithmetic.PairUpper

/-! # The absolute original pair laws after closing positive excess

The existing, unconditional equivalence of original pair criteria is
used exactly as stated. No endpoint lower estimate is re-proved.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:res-collision-upper (Proposition 3.4) and
thm:res-partial (Theorem 3.19(ii)), the established original pair
criterion restores every literal dyadic class limit from positive excess.
-/
theorem originalClassDyadicLimitsOfExcess (r R : ℕ) (hr : 0 < r)
    (hexcess : Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    d.ClassDyadicLimits r R := by
  have h := d.cor_3_25_pair_equivalences r R hr
  exact h.2.2.mp (h.2.1.mp (h.1.mp hexcess))

/-- Paper: prop:res-collision-upper (Proposition 3.4) and
thm:res-partial (Theorem 3.19(ii)), the complete absolute difference
sum for the original unit classes, at all real source scales.
-/
theorem originalAbsoluteClassErrorTendsto (r R : ℕ) (hr : 0 < r)
    (hexcess : Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => ∑ γ ∈ d.unitClasses r R,
      |d.collision r R γ u - d.collisionConstant r R γ|) atTop (𝓝 0) := by
  have hlim := originalClassDyadicLimitsOfExcess d r R hr hexcess
  have hh := tendsto_finset_sum (d.unitClasses r R) (fun γ hγ =>
    ((hlim γ hγ).sub_const (d.collisionConstant r R γ)).abs)
  simpa only [sub_self, abs_zero, sum_const_zero] using hh

/-- Paper: prop:res-collision-upper (Proposition 3.4), the full literal
D/2 < a <= D dilation average of the absolute original class error. -/
theorem originalAbsoluteDilationErrorTendsto (r R : ℕ) (hr : 0 < r)
    (hexcess : Tendsto (d.paperExcess r R) atTop (𝓝 0)) :
    Tendsto (fun Y : ℝ =>
      (∑ a ∈ PaperArray.words Y (1 / 2), ∑ γ ∈ d.unitClasses r R,
        |d.collision r R γ ((PaperParameter.D Y : ℝ) * Y / a) -
          d.collisionConstant r R γ|) / (PaperArray.M Y (1 / 2) : ℝ))
      atTop (𝓝 0) := by
  have hlim := originalAbsoluteClassErrorTendsto d r R hr hexcess
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  filter_upwards [eventually_ge_atTop (max 1 Y₀)] with Y hY
  have hYpos : 0 < Y := by linarith [(le_max_left (1 : ℝ) Y₀).trans hY]
  have hM : (0 : ℝ) < PaperArray.M Y (1 / 2) := by
    exact_mod_cast PaperArray.M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hb : (∑ a ∈ PaperArray.words Y (1 / 2), ∑ γ ∈ d.unitClasses r R,
      |d.collision r R γ ((PaperParameter.D Y : ℝ) * Y / a) -
        d.collisionConstant r R γ|) / (PaperArray.M Y (1 / 2) : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ _a ∈ PaperArray.words Y (1 / 2), ε / 2 := by
        apply sum_le_sum
        intro a ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
        have haD : (a : ℝ) ≤ PaperParameter.D Y := by exact_mod_cast dilations_le ha
        have hYu : Y ≤ (PaperParameter.D Y : ℝ) * Y / a := by
          apply (le_div_iff₀ ha0).mpr
          nlinarith
        exact (hY₀ _ (((le_max_right (1 : ℝ) Y₀).trans hY).trans hYu)).le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, PaperArray.M]; ring
  have hn : 0 ≤ (∑ a ∈ PaperArray.words Y (1 / 2), ∑ γ ∈ d.unitClasses r R,
      |d.collision r R γ ((PaperParameter.D Y : ℝ) * Y / a) -
        d.collisionConstant r R γ|) / (PaperArray.M Y (1 / 2) : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hM.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  linarith

end LambertDigits.Partial

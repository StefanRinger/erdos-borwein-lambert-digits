import LambertDigits.Additive.ColoredPhaseHitCounts
import LambertDigits.Additive.PhaseVoidExterior

/-! # Exact two-sided count-test comparison with all original sources -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every bounded inner count test differs from the true H test only when
there is a genuine outside source, at cost at most one. -/
theorem arithmeticInnerCountTestExterior (w : ℕ → ℕ) (m L x : ℕ)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |φ (arithmeticInnerCount w m L x)-φ (H w (m+x))| ≤
      if TameModel.outsideHits w m L x then 1 else 0 := by
  by_cases hout : TameModel.outsideHits w m L x
  · rw [if_pos hout]
    exact abs_le.mpr ⟨by linarith [hφ0 (arithmeticInnerCount w m L x),hφ1 (H w (m+x))],
      by linarith [hφ1 (arithmeticInnerCount w m L x),hφ0 (H w (m+x))]⟩
  · rw [if_neg hout,arithmeticInnerCountEqH w m L x hout,sub_self,abs_zero]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact phase normalization costs only g times the original exterior
source test for every bounded actual multiplicity test, in both directions. -/
theorem arithmeticPhaseCountSubOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (hds : ds.Nonempty) (x₀ ell L n : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ < ell) (hphase : g ∣ ell-x₀) (b : Fin g)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |arithmeticPhaseCountMean w ds x₀ ell L n n g b φ-
      phaseOutputCellMean (fun m => φ (H w m)) ds x₀ ell n g b| ≤
        (g : ℝ) * ((∑ d ∈ ds, TameModel.outsideCellTest w (coverIndex d n) L x₀ ell) /
          (ds.card : ℝ)) := by
  unfold arithmeticPhaseCountMean phaseOutputCellMean
  rw [← sub_div,abs_div]
  have hden : |(phaseCellCount ds x₀ ell g : ℝ)| = (phaseCellCount ds x₀ ell g : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [hden,← sum_sub_distrib]
  apply le_trans _ (phaseExteriorCellMeanLe w ds hds x₀ ell L n hg hx hphase b)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun dx hdx => arithmeticInnerCountTestExterior w (coverIndex dx.1 n) L dx.2 φ hφ0 hφ1))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The same two-sided true-source count comparison holds in the original AP
source mean, with no changed or conditional probability measure. -/
theorem arithmeticPhaseCountSampleSubOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (hds : ds.Nonempty) (x₀ ell L Q : ℕ) (N : ℝ) (hQ : 0 < Q) {g : ℕ}
    (hg : 0 < g) (hx : x₀ < ell) (hphase : g ∣ ell-x₀) (b : Fin g)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |samplesMean N Q (fun n => arithmeticPhaseCountMean w ds x₀ ell L n n g b φ)-
      phaseOutputSampleMean (fun m => φ (H w m)) N Q ds x₀ ell g b| ≤
        (g : ℝ) * ((∑ d ∈ ds, samplesMean N Q (fun n =>
          TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)) / (ds.card : ℝ)) := by
  unfold phaseOutputSampleMean
  simp_rw [← sum_point_mass_mul hQ]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ sample N, |pointMass N Q n *
        arithmeticPhaseCountMean w ds x₀ ell L n n g b φ-
        pointMass N Q n * phaseOutputCellMean (fun m => φ (H w m)) ds x₀ ell n g b| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ sample N, pointMass N Q n * ((g : ℝ) *
        ((∑ d ∈ ds, TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)/(ds.card : ℝ))) := by
      apply sum_le_sum
      intro n hn
      rw [← mul_sub,abs_mul,abs_of_nonneg (point_mass_nonneg N Q n)]
      exact mul_le_mul_of_nonneg_left
        (arithmeticPhaseCountSubOutputExterior w ds hds x₀ ell L n hg hx hphase b φ hφ0 hφ1)
        (point_mass_nonneg N Q n)
    _ = _ := by
      simp_rw [← mul_div_assoc,mul_sum,← sum_div]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro n hn
      ring

end LambertDigits.Additive

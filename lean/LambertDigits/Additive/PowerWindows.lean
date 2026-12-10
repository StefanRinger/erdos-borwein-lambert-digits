import LambertDigits.Additive.NonlinearSourceWindowPositions
import LambertDigits.Additive.NonlinearSourceWindows
import LambertDigits.Poisson.Hits.VectorSelection

/-! # Genuine joint Poisson H-words for nonlinear prime-count shifts -/
noncomputable section
open Filter Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Poisson.Hits
open scoped Classical Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
joint characteristic function of every fixed consecutive H-word tends to
the independent Pois(1) product, uniformly in its whole Fourier vector
and through every real output scale. -/
theorem powerWindowCharacteristicUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2 < alpha) (ha3 : alpha < 3) (R : ℕ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,∀theta : Fin R → ℝ,
      ‖LambertDigits.Digits.Laws.scaleMean (Nonlinear.powerWindowTest alpha R theta) Y-
        LambertDigits.Digits.Laws.poissonMinus R theta‖ ≤ ε := by
  have ha0 : 0 < alpha := by linarith
  let η : ℝ := min (1/4) (ε/20)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hhalf : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηeps : 5*η ≤ ε/4 := by have := min_le_right (1/4 : ℝ) (ε/20); dsimp only [η]; linarith
  filter_upwards [Nonlinear.sourceWindowMeanUniform hAS ha ha3 hη hhalf R hR (ε/4) (by positivity),
    Nonlinear.sourceWindowPositionsEventually ha0 ha3 R hR (ε/4) (by positivity)]
    with Y hsource hpositions theta
  have hp := hpositions η hη hhalf theta
  rw [norm_sub_rev] at hp
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (LambertDigits.Digits.Laws.scaleMean (Nonlinear.powerWindowTest alpha R theta) Y)
    (Nonlinear.sourceWindowMean alpha η Y R theta) (LambertDigits.Digits.Laws.poissonMinus R theta)
  have hs := hsource theta
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
fixed genuine consecutive vector (H(m+1),...,H(m+R)) has the independent
Pois(1) product law on the complete real dyadic scale filter. All model,
moment, source, exterior, position and dilation inputs are proved. -/
theorem powerWindows (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha : ℝ}
    (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    windowPoissonOn (H (powerOmegaShift alpha)) Set.univ := by
  intro R hR theta
  have ht : Tendsto (LambertDigits.Digits.Laws.scaleMean (Nonlinear.powerWindowTest alpha R theta)) atTop
      (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [powerWindowCharacteristicUniform hAS ha ha3 R (by omega)
      (ε/2) (by positivity)] with Y hY
    rw [dist_eq_norm]
    exact (hY theta).trans_lt (by linarith)
  have he : Nonlinear.powerWindowTest alpha R theta=
      (fun m => windowVectorTest theta (fun j => H (powerOmegaShift alpha) (m+(j.val+1)))) := by
    funext m
    rfl
  rw [he] at ht
  simpa only [Filter.principal_univ,inf_top_eq] using ht

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerWindows

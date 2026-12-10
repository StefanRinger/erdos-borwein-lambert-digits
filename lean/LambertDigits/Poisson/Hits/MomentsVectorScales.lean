import LambertDigits.Poisson.Hits.MomentsVectorMass

/-! # Actual empirical vector distributions and the Poisson characteristic function -/
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

private theorem vector_sample_nonempty {Y : ℝ} (hY : 1 ≤ Y) :
    (LambertDigits.Arithmetic.Model.sample Y).Nonempty := by
  have he := (abs_lt.mp (LambertDigits.Arithmetic.Model.sample_card_error (by linarith : 0 ≤ Y))).1
  apply card_pos.mp
  exact_mod_cast (show (0 : ℝ) < (LambertDigits.Arithmetic.Model.sample Y).card by linarith)

/-- The actual empirical vector measure; small scales are only totalized. -/
def scalesVectorDistribution {r : ℕ} (a : ℕ → Fin r → ℕ) (Y : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
  if hY : 1 ≤ Y then
    finsetVectorDistribution (LambertDigits.Arithmetic.Model.sample Y) (vector_sample_nonempty hY) a
  else finsetVectorDistribution {0} (singleton_nonempty 0) a

theorem scales_vector_distribution_event_c {r : ℕ} (a : ℕ → Fin r → ℕ)
    (E : Set (EuclideanSpace ℝ (Fin r))) (hE : MeasurableSet E)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (((scalesVectorDistribution a Y : Measure _).real E) : ℂ) =
      meanFinC (LambertDigits.Arithmetic.Model.sample Y)
        (fun n => if natCountVector (a n) ∈ E then 1 else 0) := by
  rw [scalesVectorDistribution, dif_pos hY]
  exact finset_vector_distribution_event_c _ _ a E hE

theorem scales_vector_distribution_char_error {r : ℕ} (a : ℕ → Fin r → ℕ)
    (theta : EuclideanSpace ℝ (Fin r)) {Y : ℝ} (hY : 1 ≤ Y) :
    ‖charFun (scalesVectorDistribution a Y : Measure _) theta -
      LambertDigits.Digits.Laws.scaleMean (fun n => windowVectorTest (fun j => theta j) (a n)) Y‖ ≤
        1 / Y := by
  rw [scalesVectorDistribution, dif_pos hY, finset_vector_distribution_char_fun]
  exact norm_uniformC_sub_scaleMean_le _ (fun n => (norm_window_vector_test _ _).le) hY

/-- The joint Fourier limit is exported as weak convergence of the actual
empirical count vectors. The scale filter remains unchanged. -/
theorem scales_vector_distribution_weak {r : ℕ}
    (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean (fun n => windowVectorTest theta (a n))) l
        (𝓝 (poissonVectorCF mu theta))) :
    Tendsto (scalesVectorDistribution a) l
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu)) := by
  apply vector_weak_of_characteristic _ mu
  intro theta
  have hrate : Tendsto (fun Y : ℝ => 1 / Y) l (𝓝 0) := by
    simpa only [one_div] using
      ((tendsto_inv_atTop_zero : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0)).mono_left hl)
  have he : Tendsto (fun Y =>
      charFun (scalesVectorDistribution a Y : Measure _) theta -
        LambertDigits.Digits.Laws.scaleMean (fun n => windowVectorTest (fun j => theta j) (a n)) Y)
      l (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl] with Y hY
    exact scales_vector_distribution_char_error a theta hY
  have hout := (hchar (fun j => theta j)).add he
  simpa only [add_sub_cancel, add_zero] using hout

#print axioms scales_vector_distribution_event_c
#print axioms scales_vector_distribution_char_error
#print axioms scales_vector_distribution_weak

end LambertDigits.Poisson.Hits

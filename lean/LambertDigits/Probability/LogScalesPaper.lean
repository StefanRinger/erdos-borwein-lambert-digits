import LambertDigits.Probability.LogScalesSelection
import LambertDigits.Probability.LogScalesFromTwo

/-! # Lemma in the literal paper normalization

The input uses F_R(u)/u in the volume lintegral and exponents 3/5,9/10.
The output starts at 2. The extended nonnegative integral prevents a
nonintegrable function from being accepted as a zero Bochner integral.

The paper's final statement mentions only boundedness of G. The measurability
needed for its integral is assumed explicitly here: StronglyMeasurable in
a general Banach space, ordinary measurability for real or complex tests.
This is the recorded clarification.
-/
noncomputable section
open scoped Classical Topology ENNReal
open MeasureTheory Set Filter
namespace LambertDigits.Probability

/-- The weighted-measure definition corresponds exactly to the integrand F(u)/u. -/
theorem log_scales_mass_lintegral_volume {G : ℝ → ℝ} (hG : Measurable G)
    (hG0 : ∀ u, 0 ≤ G u) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ u in A, ENNReal.ofReal (G u) ∂logScalesMass) =
      ∫⁻ u in A, ENNReal.ofReal (G u / u) := by
  have hw : Measurable (fun u : ℝ => ENNReal.ofReal u⁻¹) :=
    measurable_id.inv.ennreal_ofReal
  rw [logScalesMass, setLIntegral_withDensity_eq_setLIntegral_mul volume
    hw hG.ennreal_ofReal hA]
  apply lintegral_congr
  intro u
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul' (hG0 u)]
  congr 1
  ring

/-- The unchanged nonnegative o_R(logX) hypothesis from the paper. -/
def logScalesPaperSmall (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ R, Tendsto (fun X : ℝ =>
    (∫⁻ u in Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)), ENNReal.ofReal (F R u / u)) /
      ENNReal.ofReal (Real.log X)) atTop (𝓝 0)

/-- Both representations of the same input hypothesis are exactly equal. -/
theorem log_scales_paper_small_iff {F : ℕ → ℝ → ℝ} (hF : ∀ R, Measurable (F R))
    (hF0 : ∀ R u, 0 ≤ F R u) : logScalesPaperSmall F ↔ logScalesWindowSmall F := by
  have he (R : ℕ) : logScalesWindowMean (F R) =
      fun X : ℝ =>
        (∫⁻ u in Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)), ENNReal.ofReal (F R u / u)) /
          ENNReal.ofReal (Real.log X) := by
    funext X
    rw [logScalesWindowMean, log_scales_mass_lintegral_volume (hF R) (hF0 R) measurableSet_Ioc]
  simp only [logScalesPaperSmall, logScalesWindowSmall, he]

/-- Lemma: a common measurable set, density one from 2 at every endpoint,
and convergence of each fixed test.
-/
theorem lemma3_15_paper {F : ℕ → ℝ → ℝ}
    (hF : ∀ R, Measurable (F R)) (hF0 : ∀ R u, 0 ≤ F R u)
    (hklein : logScalesPaperSmall F) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ logDensityOneFromTwo Y ∧
      ∀ R, Tendsto (F R) (atTop ⊓ 𝓟 Y) (𝓝 0) := by
  obtain ⟨Y, hY, hd, ht⟩ := lemma315_good_scales hF hF0
    ((log_scales_paper_small_iff hF hF0).mp hklein)
  exact ⟨Y, hY, (log_density_one_iff_from_two hY).mp hd, ht⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The final statement of Lemma holds on the same once-selected set
for every bounded measurable Banach-space statistic having a limit there.
-/
theorem lemma315_paper_with_means {F : ℕ → ℝ → ℝ}
    (hF : ∀ R, Measurable (F R)) (hF0 : ∀ R u, 0 ≤ F R u)
    (hklein : logScalesPaperSmall F) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ logDensityOneFromTwo Y ∧
      (∀ R, Tendsto (F R) (atTop ⊓ 𝓟 Y) (𝓝 0)) ∧
      ∀ (G : ℝ → E) (b : E) (B : ℝ), StronglyMeasurable G →
        (∀ u, 1 ≤ u → ‖G u‖ ≤ B) → Tendsto G (atTop ⊓ 𝓟 Y) (𝓝 b) →
          Tendsto (logScalesMean G) atTop (𝓝 b) := by
  obtain ⟨Y, hY, hd, ht⟩ := lemma3_15_paper hF hF0 hklein
  refine ⟨Y, hY, hd, ht, ?_⟩
  intro G b B hG hB hgood
  exact log_scales_mean_tendsto hY ((log_density_one_iff_from_two hY).mpr hd) hG hB b hgood

/-- Real and complex applications need only ordinary measurability;
the regularity omitted in the paper is explicitly visible. -/
theorem log_scales_mean_tendsto_complex {Y : Set ℝ} {G : ℝ → ℂ} {B : ℝ}
    (hY : MeasurableSet Y) (hd : logDensityOneFromTwo Y) (hG : Measurable G)
    (hB : ∀ u, 1 ≤ u → ‖G u‖ ≤ B) (b : ℂ)
    (hgut : Tendsto G (atTop ⊓ 𝓟 Y) (𝓝 b)) :
    Tendsto (logScalesMean G) atTop (𝓝 b) := by
  exact log_scales_mean_tendsto hY ((log_density_one_iff_from_two hY).mpr hd)
    hG.stronglyMeasurable hB b hgut

#print axioms log_scales_mean_tendsto_complex

#print axioms log_scales_paper_small_iff
#print axioms lemma3_15_paper
#print axioms lemma315_paper_with_means
end LambertDigits.Probability

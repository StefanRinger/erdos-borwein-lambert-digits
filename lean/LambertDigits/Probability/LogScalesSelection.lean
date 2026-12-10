import LambertDigits.Probability.LogScalesHypothesis
import LambertDigits.Probability.LogScalesDensity
import LambertDigits.Probability.LogScalesMean

/-! # Lemma: one measurable scale set for the fixed countable family

In shell j, exactly the points whose head value is at most 1/(r(j)+1)
are retained. The extended-integral hypothesis pays for deleted mass
through Markov; the density statement uses the already checked comparison
at every X.
-/
noncomputable section
open scoped BigOperators Classical Topology ENNReal
open MeasureTheory Set Filter Finset
namespace LambertDigits.Probability

/-- A single retention set chosen after the fixed test family. -/
def logGoodScales (F : ℕ → ℝ → ℝ) (r : ℕ → ℕ) : Set ℝ :=
  Iic (logShellBoundary 0) ∪
    ⋃ j : ℕ, logShell j ∩ {u | logScalesHead F (r j) u ≤ 1 / (((r j + 1 : ℕ) : ℝ))}

theorem log_good_scales_measurable {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (r : ℕ → ℕ) : MeasurableSet (logGoodScales F r) := by
  apply MeasurableSet.union measurableSet_Iic
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_Ioc.inter (measurableSet_le (log_scales_head_measurable hF (r j)) measurable_const)

/-- The thresholds belonging to the diagonal tend to zero. -/
theorem log_scales_index_threshold_zero {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun j => 1 / (((r j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr

/-- The concrete finite Markov contract on a shell. -/
theorem log_good_scales_loss {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (r : ℕ → ℕ) (j : ℕ)
    (hI : (∫⁻ u in logShell j, ENNReal.ofReal (logScalesHead F (r j) u) ∂logScalesMass) ≤
      ENNReal.ofReal (logShellWidth j / (((r j + 1 : ℕ) : ℝ) ^ 2))) :
    logShellPartialMass (logGoodScales F r)ᶜ j / logShellWidth j ≤
      1 / (((r j + 1 : ℕ) : ℝ)) := by
  have hn : (0 : ℝ) < ((r j + 1 : ℕ) : ℝ) := by positivity
  have hδ : (0 : ℝ) < 1 / (((r j + 1 : ℕ) : ℝ)) := by positivity
  have hW : 0 ≤ logShellWidth j / (((r j + 1 : ℕ) : ℝ) ^ 2) :=
    div_nonneg (log_shell_width_pos j).le (sq_nonneg _)
  have hsub : (logGoodScales F r)ᶜ ∩ logShell j ⊆
      {u ∈ logShell j | 1 / (((r j + 1 : ℕ) : ℝ)) < logScalesHead F (r j) u} := by
    intro u hu
    refine ⟨hu.2, lt_of_not_ge ?_⟩
    intro hle
    apply hu.1
    apply Or.inr
    exact Set.mem_iUnion.mpr ⟨j, hu.2, hle⟩
  have hfin : logScalesMass
      {u ∈ logShell j | 1 / (((r j + 1 : ℕ) : ℝ)) < logScalesHead F (r j) u} ≠ ⊤ := by
    apply measure_ne_top_of_subset (fun u hu => hu.1)
    rw [log_shell_mass]
    exact ENNReal.ofReal_ne_top
  have hm := log_scales_markov (μ := logScalesMass) (log_scales_head_measurable hF (r j)) hδ hW hI
  have hbound : logShellPartialMass (logGoodScales F r)ᶜ j ≤
      logShellWidth j / (((r j + 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ logScalesMass.real
          {u ∈ logShell j | 1 / (((r j + 1 : ℕ) : ℝ)) < logScalesHead F (r j) u} :=
        measureReal_mono hsub hfin
      _ ≤ (logShellWidth j / (((r j + 1 : ℕ) : ℝ) ^ 2)) /
          (1 / (((r j + 1 : ℕ) : ℝ))) := hm
      _ = _ := by field_simp [hn.ne']
  apply (div_le_iff₀ (log_shell_width_pos j)).mpr
  calc
    _ ≤ logShellWidth j / (((r j + 1 : ℕ) : ℝ)) := hbound
    _ = _ := by ring

/-- On the common set, every previously fixed test tends to zero. -/
theorem log_good_scales_test_tendsto {F : ℕ → ℝ → ℝ}
    (hF0 : ∀ i u, 0 ≤ F i u) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (R : ℕ) :
    Tendsto (F R) (atTop ⊓ 𝓟 (logGoodScales F r)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hR := hr.eventually (eventually_ge_atTop R)
  have hδ := (log_scales_index_threshold_zero hr).eventually (Iio_mem_nhds hε)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hR.and hδ)
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (logShellBoundary J + 1)] with u hu huY
  have hJu : logShellBoundary J < u := by linarith
  change u ∈ Iic (logShellBoundary 0) ∪
    ⋃ j : ℕ, logShell j ∩ {u | logScalesHead F (r j) u ≤ 1 / (((r j + 1 : ℕ) : ℝ))} at huY
  rcases huY with hinit | hrest
  · have h0 := log_shell_boundary_strict_mono.monotone (Nat.zero_le J)
    exact False.elim ((not_lt_of_ge (hinit.trans h0)) hJu)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hrest
    have hJj : J ≤ j := by
      by_contra h
      have hjJ : j + 1 ≤ J := by omega
      have hupper := hj.1.2.trans (log_shell_boundary_strict_mono.monotone hjJ)
      linarith
    have hb := hJ j hJj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF0 R u)]
    exact lt_of_le_of_lt ((log_scales_head_term_le hF0 hb.1 u).trans hj.2) hb.2

/-- The deleted mass is o(logX) at every endpoint. -/
theorem log_good_scales_density_one {F : ℕ → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hI : ∀ᶠ j in atTop,
      (∫⁻ u in logShell j, ENNReal.ofReal (logScalesHead F (r j) u) ∂logScalesMass) ≤
        ENNReal.ofReal (logShellWidth j / (((r j + 1 : ℕ) : ℝ) ^ 2))) :
    logDensityOne (logGoodScales F r) := by
  apply log_density_one_of_shells (log_good_scales_measurable hF r)
  apply squeeze_zero'
    (Eventually.of_forall (fun j => div_nonneg
      (log_shell_partial_mass_nonneg (logGoodScales F r)ᶜ j) (log_shell_width_pos j).le))
    (hI.mono (fun j hj => log_good_scales_loss hF r j hj))
    (log_scales_index_threshold_zero hr)

/-- Lemma: one measurable set for the fixed countable test family.
Indices 0,1,… merely reindex the paper indices 1,2,….
-/
theorem lemma315_good_scales {F : ℕ → ℝ → ℝ}
    (hF : ∀ R, Measurable (F R)) (hF0 : ∀ R u, 0 ≤ F R u)
    (hklein : logScalesWindowSmall F) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ logDensityOne Y ∧
      ∀ R, Tendsto (F R) (atTop ⊓ 𝓟 Y) (𝓝 0) := by
  let P (R j : ℕ) : Prop :=
    (∫⁻ u in logShell j, ENNReal.ofReal (logScalesHead F R u) ∂logScalesMass) ≤
      ENNReal.ofReal (logShellWidth j / (((R + 1 : ℕ) : ℝ) ^ 2))
  have hP (R : ℕ) : ∀ᶠ j in atTop, P R j := log_scales_head_eventually hF hF0 hklein R
  obtain ⟨r, hr, _, hri⟩ := log_scales_diagonal P hP
  refine ⟨logGoodScales F r, log_good_scales_measurable hF r,
    log_good_scales_density_one hF hr hri, ?_⟩
  exact log_good_scales_test_tendsto hF0 hr

#print axioms log_good_scales_loss
#print axioms log_good_scales_density_one
#print axioms log_good_scales_test_tendsto
#print axioms lemma315_good_scales
end LambertDigits.Probability

import LambertDigits.Probability.LogScalesMass
import LambertDigits.Probability.LogScalesWeightedSum

/-!
# From small deleted masses in shells to every real endpoint

The last part of a shell is bounded by the whole shell. Its following
logarithmic boundary is at most 3/2 times logX. Thus the exceptional-set
statement holds at every endpoint, not merely on the shell grid.
-/
noncomputable section
open scoped BigOperators Classical Topology ENNReal
open MeasureTheory Set Filter Finset
namespace LambertDigits.Probability

/-- The logarithmic mass of the deleted part of a shell. -/
def logShellPartialMass (B : Set ℝ) (j : ℕ) : ℝ :=
  logScalesMass.real (B ∩ logShell j)

theorem log_shell_boundary_one_lt (j : ℕ) : 1 < logShellBoundary j :=
  Real.one_lt_exp_iff.mpr (log_shell_time_pos j)

@[simp] theorem log_shell_mass (j : ℕ) :
    logScalesMass (logShell j) = ENNReal.ofReal (logShellWidth j) := by
  unfold logShell
  rw [log_scales_mass_ioc (log_shell_boundary_pos j)
    (log_shell_boundary_strict_mono.monotone (Nat.le_succ j)), log_shell_boundary_log, log_shell_boundary_log]
  rfl

theorem log_shell_partial_mass_nonneg (B : Set ℝ) (j : ℕ) : 0 ≤ logShellPartialMass B j :=
  ENNReal.toReal_nonneg

theorem log_shell_partial_mass_le (B : Set ℝ) (j : ℕ) :
    logShellPartialMass B j ≤ logShellWidth j := by
  have hn : logScalesMass (logShell j) ≠ ⊤ := by rw [log_shell_mass]; exact ENNReal.ofReal_ne_top
  calc
    _ ≤ logScalesMass.real (logShell j) := measureReal_mono inter_subset_right hn
    _ = _ := by rw [measureReal_def, log_shell_mass, ENNReal.toReal_ofReal (log_shell_width_pos j).le]

/-- The finite sum decomposes the actual exceptional measure exactly. -/
theorem log_shell_partial_mass_sum {B : Set ℝ} (hB : MeasurableSet B) (n : ℕ) :
    logScalesPartialMass B (logShellBoundary n) =
      logScalesPartialMass B (logShellBoundary 0) + ∑ j ∈ range n, logShellPartialMass B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [log_scales_partial_mass_add hB (log_shell_boundary_one_lt n).le
      (log_shell_boundary_strict_mono.monotone (Nat.le_succ n)), ih, sum_range_succ]
    dsimp only [logShellPartialMass, logShell]
    ring

/-- First the density statement on the exponential shell grid. -/
theorem log_shell_partial_mass_lattice_zero {B : Set ℝ} (hB : MeasurableSet B)
    (hklein : Tendsto (fun j => logShellPartialMass B j / logShellWidth j) atTop (𝓝 0)) :
    Tendsto (fun n => logScalesPartialMass B (logShellBoundary n) / logShellTime n)
      atTop (𝓝 0) := by
  let a (j : ℕ) : ℝ := logShellPartialMass B j / logShellWidth j
  have ha (j : ℕ) : 0 ≤ a j :=
    div_nonneg (log_shell_partial_mass_nonneg B j) (log_shell_width_pos j).le
  have hw := log_shell_weighted_sum_zero a ha hklein
  have hc : Tendsto (fun n => logScalesPartialMass B (logShellBoundary 0) / logShellTime n)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := logScalesPartialMass B (logShellBoundary 0))).mul
        (tendsto_inv_atTop_zero.comp log_shell_time_tendsto)
  have hs := hc.add hw
  simp only [add_zero] at hs
  apply hs.congr
  intro n
  rw [log_shell_partial_mass_sum hB n, add_div]
  congr 1
  apply congrArg (fun t : ℝ => t / logShellTime n)
  apply sum_congr rfl
  intro j _
  dsimp only [a]
  field_simp [(log_shell_width_pos j).ne']

/-- The indispensable endpoint step for all real X. -/
theorem log_scales_partial_mass_all_endpoints {B : Set ℝ}
    (hgrid : Tendsto (fun n => logScalesPartialMass B (logShellBoundary n) / logShellTime n)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => logScalesPartialMass B X / Real.log X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgrid.eventually (Iio_mem_nhds hε2))
  filter_upwards [eventually_ge_atTop (logShellBoundary N)] with X hX
  have hX0 : logShellBoundary 0 ≤ X :=
    (log_shell_boundary_strict_mono.monotone (Nat.zero_le N)).trans hX
  obtain ⟨j, hjlo, hjhi⟩ := log_shell_index hX0
  have hNj : N ≤ j + 1 := by
    have h : logShellBoundary N < logShellBoundary (j + 1) := hX.trans_lt hjhi
    exact le_of_lt (log_shell_boundary_strict_mono.lt_iff_lt.mp h)
  have hbound := (div_lt_iff₀ (log_shell_time_pos (j + 1))).mp (hN (j + 1) hNj)
  have hmono := log_scales_partial_mass_monotone B hjhi.le
  have hnext := log_shell_next_time_le hjlo
  have hX1 : 1 < X := (log_shell_boundary_one_lt N).trans_le hX
  have hlog := Real.log_pos hX1
  have hnorm : 0 ≤ logScalesPartialMass B X / Real.log X :=
    div_nonneg (log_scales_partial_mass_nonneg B X) hlog.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnorm]
  apply (div_lt_iff₀ hlog).mpr
  have hmul := mul_le_mul_of_nonneg_left hnext hε2.le
  nlinarith

/-- Small relative deleted mass in the shells suffices for density zero at every endpoint. -/
theorem log_scales_partial_mass_zero_of_shells {B : Set ℝ} (hB : MeasurableSet B)
    (hklein : Tendsto (fun j => logShellPartialMass B j / logShellWidth j) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => logScalesPartialMass B X / Real.log X) atTop (𝓝 0) :=
  log_scales_partial_mass_all_endpoints (log_shell_partial_mass_lattice_zero hB hklein)

/-- The interface to the already established logarithmic mean convergence. -/
theorem log_density_one_of_shells {Y : Set ℝ} (hY : MeasurableSet Y)
    (hklein : Tendsto (fun j => logShellPartialMass Yᶜ j / logShellWidth j) atTop (𝓝 0)) :
    logDensityOne Y := by
  simpa only [logDensityOne, log_scales_partial_mass_compl hY] using
    log_scales_partial_mass_zero_of_shells hY.compl hklein

#print axioms log_shell_partial_mass_sum
#print axioms log_scales_partial_mass_all_endpoints
#print axioms log_density_one_of_shells
end LambertDigits.Probability

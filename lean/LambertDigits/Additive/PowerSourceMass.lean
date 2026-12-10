import LambertDigits.Additive.GeneralSourceMass
import LambertDigits.Additive.PowerOmegaTailRates

/-! # Correlation-free source retention and repeated sources for floor(omega^alpha) -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear displacement cap is sublinear at every real scale. -/
theorem powerSourceDisplacementCapDivTendsto {alpha : ℝ} (ha : 0<alpha) :
    Tendsto (fun X : ℝ => (powerSourceDisplacementCap alpha X : ℝ)/X) atTop (𝓝 0) := by
  let C : ℝ := (2/log 2)^alpha+1
  have hlog : Tendsto (fun X : ℝ => (log X)^alpha/X) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_rpow_atTop alpha (by norm_num : (0 : ℝ)<1)).tendsto_div_nhds_zero
  have hlim := hlog.const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ),lambda_tendsto.eventually_ge_atTop 0]
    with X hX hLambda
  have hbound := powerSourceDisplacementCapBound ha.le hX hLambda
  have he : exp (alpha*lambda X)=(log X)^alpha := by
    rw [mul_comm,exp_mul,lambda,exp_log (log_pos (by linarith : 1<X))]
  rw [he] at hbound
  calc
    _ ≤ (C*(log X)^alpha)/X := div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by linarith)
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
finite prefix uses the same explicitly controlled nonlinear cap. -/
theorem powerPrefixDisplacementBound {alpha : ℝ} (ha : 0≤alpha) (N n : ℕ)
    (hn : n∈Icc 1 N) : powerOmegaShift alpha n≤powerSourceDisplacementCap alpha (N : ℝ) := by
  apply powerValueMonotone ha
  apply (omega_le_natLog (by have hh := (mem_Icc.mp hn).1; omega : n≠0)).trans
  apply Nat.log_mono_right
  apply (Nat.le_floor_iff (by positivity : (0 : ℝ)≤2*(N : ℝ))).mpr
  have hnn : (n : ℝ)≤(N : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  nlinarith [(Nat.cast_nonneg N : (0 : ℝ)≤N)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
positive power shift retains asymptotically all of its actual sources,
without correlation or additivity assumptions. -/
theorem powerSourceMassLower {alpha : ℝ} (ha : 0<alpha) :
    SourceMassLower (powerOmegaShift alpha) := by
  apply sourceMassLowerOfSublinearCap (powerOmegaShift alpha)
    (fun N => powerSourceDisplacementCap alpha (N : ℝ))
    (powerPrefixDisplacementBound ha.le)
  exact (powerSourceDisplacementCapDivTendsto ha).comp tendsto_natCast_atTop_atTop

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
first source moment converges to one on all real prefix scales. -/
theorem powerSourceMassMeanTendsto {alpha : ℝ} (ha : 0<alpha) :
    Tendsto (fun X : ℝ => (∑m∈Icc 1 ⌊X⌋₊,(H (powerOmegaShift alpha) m : ℝ))/X)
      atTop (𝓝 1) := sourceMassRealMeanTendsto _ (powerSourceMassLower ha)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), any proved
nonvalue lower density gives the same lower density of actual repeated
sources for the nonlinear shift, with no AS input. -/
theorem powerRepeatedSourcesLowerFromVoids {alpha : ℝ} (ha : 0<alpha) (d : ℝ)
    (hvoid : globalLowerBound (powerOmegaShift alpha) d) :
    ∀ε : ℝ,0<ε → ∃X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (d-ε)*X≤(repeatedSources (powerOmegaShift alpha) X : ℝ) :=
  repeatedSourcesLowerFromSourceMass _ (powerSourceMassLower ha) d hvoid

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerSourceMassLower
#print axioms LambertDigits.Additive.powerRepeatedSourcesLowerFromVoids

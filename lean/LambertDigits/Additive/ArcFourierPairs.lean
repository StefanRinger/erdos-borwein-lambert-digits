import LambertDigits.Additive.ArcKernels

/-! # Exact arithmetic pair decomposition over all c frequency arcs -/
noncomputable section
open Finset MeasureTheory LambertDigits.Collision LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
actual pair-source character mean over the c frequency arcs. -/
def arcSourceMean (f : ℕ → ℕ) (c b : ℕ) (u v : ℝ) : ℂ :=
  (1/(u : ℂ))*∑ n ∈ Ioc ⌊u⌋₊ ⌊2*u⌋₊, arcCharacterMean c (plusDefectF f n b) v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal arc-source mean is the average of actual shifted correlations. -/
theorem arcSourceMeanEq (f : ℕ → ℕ) (c b : ℕ) (u v : ℝ) :
    arcSourceMean f c b u v =
      (1/(c : ℂ))*∑ j : Fin c, plusPhasesMeanF f (((j.val : ℝ)+v)/(c : ℝ)) b u := by
  unfold arcSourceMean arcCharacterMean plusPhasesMeanF
  simp_rw [←mul_sum]
  rw [sum_comm]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
actual arc-source mean is continuous in the local frequency variable. -/
theorem arcSourceMeanContinuous (f : ℕ → ℕ) (c b : ℕ) (u : ℝ) :
    Continuous (arcSourceMean f c b u) := by
  unfold arcSourceMean
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact arcCharacterMeanContinuous c _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
complete actual Fourier contribution over all c arcs. -/
def arcFullContribution (f : ℕ → ℕ) (c : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (LambertDigits.Collision.H X), ∫ v, arcSourceMean f c b u v ∂frequencyMass

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
actual residue-sensitive low-frequency contribution. -/
def arcLowContribution (f : ℕ → ℕ) (c : ℕ) (X u : ℝ) : ℂ :=
  (1/(u : ℂ))*∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
    ∑ n ∈ Ioc ⌊u⌋₊ ⌊2*u⌋₊, arcResidueKernel c (L₀ X) (plusDefectF f n b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
remaining high part on every actual c arc. -/
def arcHighContribution (f : ℕ → ℕ) (c : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
    ∫ v, (highWeight X v : ℂ)*arcSourceMean f c b u v ∂frequencyMass

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full
arc integral counts precisely the genuine short source collisions. -/
theorem arcFullContributionEqCount (f : ℕ → ℕ) {c : ℕ} (hc : 0<c) (X u : ℝ) :
    arcFullContribution f c X u = (fullPlusShortSumF f X u : ℂ) := by
  have hsingle (b : ℕ) : (∫ v, arcSourceMean f c b u v ∂frequencyMass) =
      ((fullPairSources (shift f) ⌊u⌋₊ ⌊2*u⌋₊ b).card : ℂ)/(u : ℂ) := by
    unfold arcSourceMean
    rw [integral_const_mul,←finiteCountArcFourier (Ioc ⌊u⌋₊ ⌊2*u⌋₊)
      (fun n => plusDefectF f n b) hc]
    have hset : (Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (fun n => plusDefectF f n b=0) =
        fullPairSources (shift f) ⌊u⌋₊ ⌊2*u⌋₊ b := by
      ext n
      simp only [mem_filter,fullPairSources,plus_defect_f_eq_zero_iff]
    rw [hset]
    ring
  unfold arcFullContribution fullPlusShortSumF
  simp only [hsingle,←sum_div,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
explicit scaled lattice kernel is exactly the low arc-source integral. -/
theorem arcLowContributionEqIntegral (f : ℕ → ℕ) {c : ℕ} (hc : 0<c)
    {X : ℝ} (hL : 4≤L₀ X) (u : ℝ) :
    arcLowContribution f c X u = ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ∫ v, (eta (L₀ X*v) : ℂ)*arcSourceMean f c b u v ∂frequencyMass := by
  unfold arcLowContribution arcSourceMean
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hp (v : ℝ) : (eta (L₀ X*v) : ℂ)*
      ((1/(u : ℂ))*∑ n ∈ Ioc ⌊u⌋₊ ⌊2*u⌋₊,arcCharacterMean c (plusDefectF f n b) v) =
      (1/(u : ℂ))*∑ n ∈ Ioc ⌊u⌋₊ ⌊2*u⌋₊,
        (eta (L₀ X*v) : ℂ)*arcCharacterMean c (plusDefectF f n b) v := by
    rw [←mul_sum]
    ring
  simp_rw [hp]
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [arcCharacterLowIntegral hc hL]
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (arcCharacterMeanContinuous c _)).continuousOn.integrableOn_Icc

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
decomposition of the genuine pair count into the low and high c-arc parts. -/
theorem arcFullContributionEqLowAddHigh (f : ℕ → ℕ) {c : ℕ} (hc : 0<c)
    {X : ℝ} (hL : 4≤L₀ X) (u : ℝ) :
    arcFullContribution f c X u = arcLowContribution f c X u+arcHighContribution f c X u := by
  rw [arcLowContributionEqIntegral f hc hL]
  unfold arcFullContribution arcHighContribution
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun v => (eta (L₀ X*v) : ℂ)*arcSourceMean f c b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (arcSourceMeanContinuous f c b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun v => (highWeight X v : ℂ)*arcSourceMean f c b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (arcSourceMeanContinuous f c b u)).continuousOn.integrableOn_Icc
  rw [←integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [highWeight,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.arcFullContributionEqCount
#print axioms LambertDigits.Additive.arcFullContributionEqLowAddHigh

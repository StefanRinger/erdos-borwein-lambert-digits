import LambertDigits.NumberFields.Binary.Law.OriginalPairs
import LambertDigits.Additive.ArcKernels

/-!
# All frequency arcs for the original partially active pair count

This module consumes the already established free finite arc character
and kernel identities. The arithmetic defect and both marks are original.
The sum uses positive gaps and therefore has the unordered-pair normalization;
there is no extra factor two in this definition.
-/

noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators

namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual weighted exponent and original marks are retained.
-/
def originalPairDefect (r n b : ℕ) : ℤ :=
  (d.exponent (n + b) : ℤ) - d.exponent n - (r : ℤ) * b

/-- the actual weighted exponent and original marks are retained.
-/
def originalMarkedSources (r R γ b : ℕ) (u : ℝ) : Finset ℕ :=
  (LambertDigits.Arithmetic.Model.sample u).filter (fun n =>
    originalClass d r R γ n ∧ originalClass d r R γ (n + b))

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalPairPhaseMeanEqFiltered (r R γ b : ℕ) (u θ : ℝ) :
    originalPairPhaseMean d r R γ b u θ = (1 / (u : ℂ)) *
      ∑ n ∈ originalMarkedSources d r R γ b u,
        ePhase (θ * (originalPairDefect d r n b : ℝ)) := by
  unfold originalPairPhaseMean sourcesMean originalMarkedSources originalPairDefect
  rw [sum_filter]
  simp only [ite_mul, one_mul, zero_mul]
  ring

/-- the actual weighted exponent and original marks are retained.
-/
def originalArcSourceMean (r R γ b : ℕ) (u v : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d r R γ b u,
    LambertDigits.Additive.arcCharacterMean t (originalPairDefect d r n b) v

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcSourceMeanEq (r R γ b : ℕ) (u v : ℝ) :
    originalArcSourceMean d r R γ b u v =
      (1 / (t : ℂ)) * ∑ j : Fin t,
        originalPairPhaseMean d r R γ b u (((j.val : ℝ) + v) / (t : ℝ)) := by
  simp_rw [originalPairPhaseMeanEqFiltered]
  unfold originalArcSourceMean LambertDigits.Additive.arcCharacterMean
  simp_rw [← mul_sum]
  rw [sum_comm]
  ring

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcSourceMeanContinuous (r R γ b : ℕ) (u : ℝ) :
    Continuous (originalArcSourceMean d r R γ b u) := by
  unfold originalArcSourceMean
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact LambertDigits.Additive.arcCharacterMeanContinuous t _

/-- the actual weighted exponent and original marks are retained.
-/
def originalArcFullContribution (r R γ : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ v, originalArcSourceMean d r R γ b u v ∂frequencyMass

/-- the actual weighted exponent and original marks are retained.
-/
def originalArcLowContribution (r R γ : ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X),
    ∑ n ∈ originalMarkedSources d r R γ b u,
      LambertDigits.Additive.arcResidueKernel t (L₀ X) (originalPairDefect d r n b)

/-- the actual weighted exponent and original marks are retained.
-/
def originalArcHighContribution (r R γ : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X),
    ∫ v, (highWeight X v : ℂ) * originalArcSourceMean d r R γ b u v ∂frequencyMass

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcFullContributionEqCount (r R γ : ℕ) (X u : ℝ) :
    originalArcFullContribution d r R γ X u =
      (∑ b ∈ Icc 1 (H X),
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ)) / u := by
  have hsingle (b : ℕ) :
      (∫ v, originalArcSourceMean d r R γ b u v ∂frequencyMass) =
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u := by
    unfold originalArcSourceMean
    rw [integral_const_mul, ← LambertDigits.Additive.finiteCountArcFourier
      (originalMarkedSources d r R γ b u) (fun n => originalPairDefect d r n b) d.one_le_t]
    have hset : (originalMarkedSources d r R γ b u).filter
        (fun n => originalPairDefect d r n b = 0) =
        originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b := by
      ext n
      simp only [originalMarkedSources, originalPairDefect, originalShortSources,
        mem_filter, sub_eq_zero]
      tauto
    rw [hset]
    ring
  unfold originalArcFullContribution
  simp only [hsingle, ← sum_div]

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcLowContributionEqIntegral (r R γ : ℕ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    originalArcLowContribution d r R γ X u = ∑ b ∈ Icc 1 (H X),
      ∫ v, (eta (L₀ X * v) : ℂ) * originalArcSourceMean d r R γ b u v ∂frequencyMass := by
  unfold originalArcLowContribution originalArcSourceMean
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hp (v : ℝ) : (eta (L₀ X * v) : ℂ) *
      ((1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d r R γ b u,
        LambertDigits.Additive.arcCharacterMean t (originalPairDefect d r n b) v) =
      (1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d r R γ b u,
        (eta (L₀ X * v) : ℂ) *
          LambertDigits.Additive.arcCharacterMean t (originalPairDefect d r n b) v := by
    rw [← mul_sum]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [LambertDigits.Additive.arcCharacterLowIntegral d.one_le_t hL]
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (LambertDigits.Additive.arcCharacterMeanContinuous t _)).continuousOn.integrableOn_Icc

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcFullContributionEqLowAddHigh (r R γ : ℕ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    originalArcFullContribution d r R γ X u =
      originalArcLowContribution d r R γ X u + originalArcHighContribution d r R γ X u := by
  rw [originalArcLowContributionEqIntegral d r R γ hL]
  unfold originalArcFullContribution originalArcHighContribution
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun v => (eta (L₀ X * v) : ℂ) *
      originalArcSourceMean d r R γ b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (originalArcSourceMeanContinuous d r R γ b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun v => (highWeight X v : ℂ) *
      originalArcSourceMean d r R γ b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (originalArcSourceMeanContinuous d r R γ b u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end LambertDigits.NumberFields.Binary.Law

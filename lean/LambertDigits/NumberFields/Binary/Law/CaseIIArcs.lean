import LambertDigits.NumberFields.Binary.Law.OriginalArcPairs

/-! # The exact two-arc decomposition in binary Case II

The gap slope is one. Both arcs use the original arithmetic exponent and
both original marks; the auxiliary arc count is two, independently of
the arithmetic gcd parameter.
-/
noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
def caseIIArcSourceMean (R γ b : ℕ) (u v : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d 1 R γ b u,
    LambertDigits.Additive.arcCharacterMean 2 (originalPairDefect d 1 n b) v

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
theorem caseIIArcSourceMeanEq (R γ b : ℕ) (u v : ℝ) :
    caseIIArcSourceMean d R γ b u v =
      (1 / (2 : ℂ)) * ∑ j : Fin 2,
        originalPairPhaseMean d 1 R γ b u (((j.val : ℝ) + v) / (2 : ℝ)) := by
  simp_rw [originalPairPhaseMeanEqFiltered]
  unfold caseIIArcSourceMean LambertDigits.Additive.arcCharacterMean
  simp_rw [← mul_sum]
  rw [sum_comm]
  ac_rfl

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
theorem caseIIArcSourceMeanContinuous (R γ b : ℕ) (u : ℝ) :
    Continuous (caseIIArcSourceMean d R γ b u) := by
  unfold caseIIArcSourceMean
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact LambertDigits.Additive.arcCharacterMeanContinuous 2 _

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
def caseIIArcFullContribution (R γ : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ v, caseIIArcSourceMean d R γ b u v ∂frequencyMass

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
def caseIIArcLowContribution (R γ : ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X),
    ∑ n ∈ originalMarkedSources d 1 R γ b u,
      LambertDigits.Additive.arcResidueKernel 2 (L₀ X) (originalPairDefect d 1 n b)

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
def caseIIArcHighContribution (R γ : ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X),
    ∫ v, (highWeight X v : ℂ) * caseIIArcSourceMean d R γ b u v ∂frequencyMass

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
theorem caseIIArcFullContributionEqCount (R γ : ℕ) (X u : ℝ) :
    caseIIArcFullContribution d R γ X u =
      (∑ b ∈ Icc 1 (H X),
        ((originalShortSources d 1 R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ)) / u := by
  have hsingle (b : ℕ) :
      (∫ v, caseIIArcSourceMean d R γ b u v ∂frequencyMass) =
        ((originalShortSources d 1 R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℂ) / u := by
    unfold caseIIArcSourceMean
    rw [integral_const_mul, ← LambertDigits.Additive.finiteCountArcFourier
      (originalMarkedSources d 1 R γ b u) (fun n => originalPairDefect d 1 n b) (by decide : 1 ≤ 2)]
    have hset : (originalMarkedSources d 1 R γ b u).filter
        (fun n => originalPairDefect d 1 n b = 0) =
        originalShortSources d 1 R γ (LambertDigits.Arithmetic.Model.sample u) b := by
      ext n
      simp only [originalMarkedSources, originalPairDefect, originalShortSources,
        mem_filter, sub_eq_zero]
      tauto
    rw [hset]
    ring
  unfold caseIIArcFullContribution
  simp only [hsingle, ← sum_div]

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
theorem caseIIArcLowContributionEqIntegral (R γ : ℕ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    caseIIArcLowContribution d R γ X u = ∑ b ∈ Icc 1 (H X),
      ∫ v, (eta (L₀ X * v) : ℂ) * caseIIArcSourceMean d R γ b u v ∂frequencyMass := by
  unfold caseIIArcLowContribution caseIIArcSourceMean
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hp (v : ℝ) : (eta (L₀ X * v) : ℂ) *
      ((1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d 1 R γ b u,
        LambertDigits.Additive.arcCharacterMean 2 (originalPairDefect d 1 n b) v) =
      (1 / (u : ℂ)) * ∑ n ∈ originalMarkedSources d 1 R γ b u,
        (eta (L₀ X * v) : ℂ) *
          LambertDigits.Additive.arcCharacterMean 2 (originalPairDefect d 1 n b) v := by
    rw [← mul_sum]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [LambertDigits.Additive.arcCharacterLowIntegral (by decide : 1 ≤ 2) hL]
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (LambertDigits.Additive.arcCharacterMeanContinuous 2 _)).continuousOn.integrableOn_Icc

/-- Case II: the two frequency arcs retain the actual exponent and original marks.
-/
theorem caseIIArcFullContributionEqLowAddHigh (R γ : ℕ)
    {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    caseIIArcFullContribution d R γ X u =
      caseIIArcLowContribution d R γ X u + caseIIArcHighContribution d R γ X u := by
  rw [caseIIArcLowContributionEqIntegral d R γ hL]
  unfold caseIIArcFullContribution caseIIArcHighContribution
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun v => (eta (L₀ X * v) : ℂ) *
      caseIIArcSourceMean d R γ b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (caseIIArcSourceMeanContinuous d R γ b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun v => (highWeight X v : ℂ) *
      caseIIArcSourceMean d R γ b u v) frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (caseIIArcSourceMeanContinuous d R γ b u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

#print axioms caseIIArcFullContributionEqCount
#print axioms caseIIArcFullContributionEqLowAddHigh
end LambertDigits.NumberFields.Binary.Law

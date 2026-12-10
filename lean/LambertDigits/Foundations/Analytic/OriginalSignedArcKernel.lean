import LambertDigits.Foundations.Analytic.OriginalSignedLowLabels

noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois LambertDigits.Partial
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

def originalSignedMarkedSources (r R γ : ℕ) (b : ℤ) (u : ℝ) : Finset ℕ :=
  (sample u).filter (fun n => 0<(n:ℤ)+b ∧ originalClass d r R γ n ∧
    originalClass d r R γ (signedSource n b))

def originalSignedArcSourceMean (r R γ : ℕ) (b : ℤ) (u v : ℝ) : ℂ :=
  (1/(u:ℂ))*∑n∈originalSignedMarkedSources d r R γ b u,
    LambertDigits.Additive.arcCharacterMean t (originalSignedPairDefect d r n b) v

/-- Paper: eq:res-low-weighted (Equation C.12), the signed original
Fourier average is the sum over exactly its actual two marked sources. -/
theorem originalSignedPhaseMeanEqFiltered (r R γ : ℕ) (b : ℤ) (u θ : ℝ) :
    originalSignedPairPhaseMean d r R γ b u θ =
      (1/(u:ℂ))*∑n∈originalSignedMarkedSources d r R γ b u,
        ePhase (θ*(originalSignedPairDefect d r n b:ℝ)) := by
  unfold originalSignedPairPhaseMean sourcesMean originalSignedMarkedSources
    originalSignedPairDefect signedSource
  rw [sum_filter]
  simp only [ite_mul,one_mul,zero_mul]
  ring

/-- Paper: eq:res-low-weighted (Equation C.12), the actual signed
source average over all t arcs retains their exact Jacobian 1/t. -/
theorem originalSignedArcSourceMeanEq (r R γ : ℕ) (b : ℤ) (u v : ℝ) :
    originalSignedArcSourceMean d r R γ b u v =
      (1/(t:ℂ))*∑j:Fin t,
        originalSignedPairPhaseMean d r R γ b u (((j.val:ℝ)+v)/(t:ℝ)) := by
  simp_rw [originalSignedPhaseMeanEqFiltered]
  unfold originalSignedArcSourceMean LambertDigits.Additive.arcCharacterMean
  simp_rw [← mul_sum]
  rw [sum_comm]
  ring

/-- Paper: eq:res-low-weighted (Equation C.12), the full signed
original Low term is exactly the actual low-frequency t-arc integral. -/
theorem originalSignedLowContributionEqIntegral (r R γ : ℕ)
    {X : ℝ} (hL : 4≤L₀ X) (u : ℝ) :
    originalSignedLowContribution d r R γ X u =
      ∑b∈nonzeroSignedGaps (H X), ∫v,
        (eta (L₀ X*v):ℂ)*originalSignedArcSourceMean d r R γ b u v ∂frequencyMass := by
  unfold originalSignedLowContribution
  apply sum_congr rfl
  intro b hb
  have hsource : sourcesMean u (fun n =>
      if 0<(n:ℤ)+b ∧ originalClass d r R γ n ∧
          originalClass d r R γ (signedSource n b)
      then LambertDigits.Additive.arcResidueKernel t (L₀ X) (originalSignedPairDefect d r n b)
      else 0) =
      (1/(u:ℂ))*∑n∈originalSignedMarkedSources d r R γ b u,
        LambertDigits.Additive.arcResidueKernel t (L₀ X) (originalSignedPairDefect d r n b) := by
    unfold sourcesMean originalSignedMarkedSources
    rw [sum_filter]
    ring
  rw [hsource]
  unfold originalSignedArcSourceMean
  have hp (v:ℝ) : (eta (L₀ X*v):ℂ)*
      ((1/(u:ℂ))*∑n∈originalSignedMarkedSources d r R γ b u,
        LambertDigits.Additive.arcCharacterMean t (originalSignedPairDefect d r n b) v) =
      (1/(u:ℂ))*∑n∈originalSignedMarkedSources d r R γ b u,
        (eta (L₀ X*v):ℂ)*LambertDigits.Additive.arcCharacterMean t
          (originalSignedPairDefect d r n b) v := by
    rw [← mul_sum]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [LambertDigits.Additive.arcCharacterLowIntegral d.one_le_t hL]
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
      (LambertDigits.Additive.arcCharacterMeanContinuous t _)).continuousOn.integrableOn_Icc

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalSignedPhaseMeanEqFiltered
#print axioms LambertDigits.Foundations.Analytic.originalSignedArcSourceMeanEq
#print axioms LambertDigits.Foundations.Analytic.originalSignedLowContributionEqIntegral

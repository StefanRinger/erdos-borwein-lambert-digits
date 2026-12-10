import LambertDigits.Foundations.Analytic.ComplexMatrixCompression
import LambertDigits.Foundations.Analytic.GraphCompressionScale

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
variable {D V Ω : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype Ω]

/-- Paper: as:norm, the literal U+U* matrix is Hermitian for every numerical phase family.
-/
theorem hermitianPhaseMatrixConjugateSymmetry (site : V → ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) (ξ : D → ℕ → ℂ) (d : D) (i j : V) :
    hermitianPhaseMatrix site Q tuple h gate weight ξ d i j =
      star (hermitianPhaseMatrix site Q tuple h gate weight ξ d j i) := by
  simp only [hermitianPhaseMatrix,Matrix.add_apply,Matrix.conjTranspose_apply,
    star_add,star_star,add_comm]

/-- Paper: as:norm, the same finite exceptional fraction passes from the true complex nonbacktracking matrix to the projected Hermitian sum, with one absolute base.
-/
theorem complexCompressionProbability (μ : FiniteLaw Ω)
    (A : Ω → D → Matrix V V ℂ) (keep : Ω → V → Prop)
    (C K W δ : ℝ) (J : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hW : 1 ≤ W)
    (hJ : 1 ≤ J)
    (hself : ∀ ω d i j, A ω d i j = star (A ω d j i))
    (hsingle : ∀ ω d, ‖matrixOperator (A ω d)‖ ≤ 2*K)
    (hsquare : ∀ ω, ∀ v : EuclideanSpace ℂ V, coordinateProjection (keep ω) v = v →
      (∑ d, ‖matrixOperator (A ω d) v‖^2) ≤ 4*K^2*(8*W)^J*‖v‖^2)
    (htail : μ.probability (fun ω => Real.exp 1*(K*(C*Real.sqrt W)^J) <
      complexMatrixSpectralRadius (blockPhaseMatrix (A ω))) ≤ δ) :
    μ.probability (fun ω => K*((6*Real.exp 1*graphCompressionBase C)*Real.sqrt W)^J <
      ‖coordinateProjection (keep ω) * (∑ d, matrixOperator (A ω d)) *
        coordinateProjection (keep ω)‖) ≤ δ := by
  have hscale := graphCompressionScaleBounds C K W J hC hK hW
  have habsorb := graphCompressionScaleAbsorb C K W J hK (by linarith) hJ
  apply le_trans _ htail
  apply μ.average_mono
  intro ω
  by_cases hb : Real.exp 1*(K*(C*Real.sqrt W)^J) <
      complexMatrixSpectralRadius (blockPhaseMatrix (A ω))
  · rw [ite_eq_left hb]
    split_ifs <;> norm_num
  · have hr := (le_of_not_gt hb).trans hscale.2.2.2
    have hc := complexMatrixCompressionOfRadius (A ω) (keep ω)
      (graphCompressionRadius C K W J) hscale.1 (hself ω)
      (fun d => (hsingle ω d).trans hscale.2.1) (by
        intro v hv
        exact (hsquare ω v hv).trans
          (mul_le_mul_of_nonneg_right hscale.2.2.1 (sq_nonneg ‖v‖))) hr
    have hn := hc.trans habsorb
    rw [ite_eq_right (not_lt.mpr hn),ite_eq_right hb]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.hermitianPhaseMatrixConjugateSymmetry
#print axioms LambertDigits.Foundations.Analytic.complexCompressionProbability

import LambertDigits.Foundations.Analytic.PaperGraphSquare
import LambertDigits.Foundations.Analytic.PaperGraphSpectralTail
import LambertDigits.Foundations.Analytic.ComplexCompressionProbability

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:norm, the literal projected complex graph has exactly the printed exceptional-origin fraction, with C3 and A fixed before W and every moving datum.
-/
theorem paperGraphCompressionTail :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hL : 1 ≤ L)
        (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
        uniformAverage (fun x : Fin N =>
          if Real.exp (4 * primeSupplyCount W L) *
              (C₃ * Real.sqrt W) ^ primeSupplyCount W L <
            ‖paperGraphCompression h l b W L η j hh hL hW hshift ξ
              (a + (x.val : ℤ)) (a + (x.val : ℤ))‖
          then (1:ℝ) else 0) ≤ Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨C₂,hC₂,A,hA,htail⟩ := paperGraphSpectralTail
  refine ⟨6*Real.exp 1*graphCompressionBase C₂, ?_, A,hA,?_⟩
  · unfold graphCompressionBase
    positivity
  intro W hW
  filter_upwards [htail W hW,eventually_paperPrimePoolMasses W hW] with L ht hm
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hN
  let J := primeSupplyCount W L
  let K := Real.exp (4*J)
  let Agraph := fun x : Fin N =>
    paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
      (a+(x.val:ℤ)) (a+(x.val:ℤ))
  let keep := fun x : Fin N => paperGraphDegreeKeep W L (a+(x.val:ℤ))
  have hNpos : 0<N := by
    have hn : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hn
  letI : Nonempty (Fin N) := ⟨⟨0,hNpos⟩⟩
  have hV : ∀ i : Fin J,
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W J i) ≤ 2*W :=
    fun i => (hm.2.1 i).2.1
  have hblock (x : Fin N) : blockPhaseMatrix (Agraph x) =
      graphMatrix h l b W L η j hh hL hW hshift ξ
        (a+(x.val:ℤ)) (a+(x.val:ℤ)) := by
    exact (graphMatrix_literal_blocks h l b W L η j hh hL hW hshift ξ
      (a+(x.val:ℤ)) (a+(x.val:ℤ))).symm
  have htail' : (FiniteLaw.uniform (Fin N)).probability
      (fun x => Real.exp 1*(K*(C₂*Real.sqrt W)^J) <
        complexMatrixSpectralRadius (blockPhaseMatrix (Agraph x))) ≤
      Real.exp (-(2*⌊L⌋₊ : ℕ)) := by
    simp only [FiniteLaw.probability,FiniteLaw.uniform_average]
    simp_rw [hblock]
    exact ht h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hN
  have hs := complexCompressionProbability (FiniteLaw.uniform (Fin N)) Agraph keep
    C₂ K W (Real.exp (-(2*⌊L⌋₊ : ℕ))) J hC₂.le (Real.exp_pos _).le hW hm.1
    (by
      intro x d i k
      dsimp only [Agraph,paperHermitianMatrix]
      simp only [Matrix.add_apply,Matrix.conjTranspose_apply,star_add,star_star,add_comm])
    (by
      intro x d
      exact paperHermitianOperatorNorm h l b W L η j hh hL hW hshift ξ
        (a+(x.val:ℤ)) (a+(x.val:ℤ)) hξ d)
    (by
      intro x v hv
      exact paperHermitianSquareSum h l b W L η j hh hL hW hshift ξ
        (a+(x.val:ℤ)) (a+(x.val:ℤ)) hξ hV v hv)
    htail'
  simpa only [FiniteLaw.probability,FiniteLaw.uniform_average,Agraph,keep,
    paperGraphCompression,paperHermitianMatrix,J,K] using hs

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperGraphCompressionTail

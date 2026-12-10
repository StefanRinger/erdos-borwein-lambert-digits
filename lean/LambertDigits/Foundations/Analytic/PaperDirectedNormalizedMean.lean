import LambertDigits.Foundations.Analytic.PaperDirectedMeanUniform
import LambertDigits.Foundations.Analytic.DirectedBoundaryScales
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeFinalWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedNumericalPrefix

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the exact LM-normalized mean and
both overlap errors obey the claimed main term with an explicit 3 exp(-L) remainder.
-/
theorem paperDirectedNormalizedMeanUniform :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (f g : ℤ→ℂ), (∀n,‖f n‖≤1) → (∀n,‖g n‖≤1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L^A/2)≤(N:ℝ) →
      let M := (⌈Real.exp (103*L)⌉₊:ℝ)
      let D := Real.exp (4*primeSupplyCount W L)/L*
        (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L
      uniformAverage (fun x : Fin N =>
          ‖paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ f g
            (a+(x.val:ℤ))‖)/(L*M) +
          ((h:ℝ)*Real.exp (100*L+1))/M*D+2*M/(N:ℝ)*D ≤
          2*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L/L +
            3*Real.exp (-L) := by
  obtain ⟨C₃,hC₃,A,hA,hmean⟩ := paperDirectedBlockMeanUniform
  refine ⟨C₃,hC₃,A,hA,?_⟩
  intro W hW
  filter_upwards [hmean W hW,paperDirectedBoundaryUniform W hW] with L hm he
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ f g hf hg a N hN
  dsimp only
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hMp : (0:ℝ)<⌈Real.exp (103*L)⌉₊ :=
    (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hb := div_le_div_of_nonneg_right
    (hm h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ f g hf hg a N hN)
    (show 0≤L*(⌈Real.exp (103*L)⌉₊:ℝ) by positivity)
  rw [directedBlockTestNormalization L
    (Real.exp (4*primeSupplyCount W L)) ((8*W)^primeSupplyCount W L)
    ((5:ℝ)^(400*Real.log L)) ((C₃*Real.sqrt W)^primeSupplyCount W L)
    (paddingTiltNormalizer (truncatedPaddingSupply L))
    (⌈Real.exp (103*L)⌉₊:ℝ) (Real.exp (-(2*⌊L⌋₊:ℕ))) hLp.ne' hMp.ne'] at hb
  have herr := he A hA h hshift N hN
  dsimp only at herr
  linarith

/-- Paper: as:directed, the real source T supplies the
exact natural cutoff required by the block theorem, without changing its denominator.
-/
theorem paperDirectedRealCutoff (L T : ℝ) (A : ℕ)
    (hL : 2≤L) (hA : 1≤A) (hT : Real.exp (L^A)≤T) :
    Real.exp (L^A/2)≤(⌊T⌋₊:ℝ) ∧ 1≤T := by
  have hLp : 1≤L := by linarith
  have hpow : 2≤L^A := by
    exact hL.trans (by simpa only [pow_one] using pow_le_pow_right₀ hLp hA)
  exact ⟨floor_exp_half_bound _ _ hpow hT,
    (Real.one_le_exp (by positivity)).trans hT⟩

/-- Paper: as:directed, the true real denominator T is
at least its floor; its prefix norm is therefore bounded by the natural-cutoff norm.
-/
theorem paperDirectedRealDenominator (F : ℕ→ℂ) (T : ℝ) (hT : 1≤T) :
    ‖positivePrefix F ⌊T⌋₊/(T:ℂ)‖ ≤
      ‖positivePrefix F ⌊T⌋₊/(⌊T⌋₊:ℂ)‖ :=
  positivePrefix_real_denominator_le F T hT

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedNormalizedMeanUniform
#print axioms LambertDigits.Foundations.Analytic.paperDirectedRealCutoff
#print axioms LambertDigits.Foundations.Analytic.paperDirectedRealDenominator

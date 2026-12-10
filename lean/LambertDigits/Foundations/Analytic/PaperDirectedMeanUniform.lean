import LambertDigits.Foundations.Analytic.PaperDirectedTesting
import LambertDigits.Foundations.Analytic.PaperPaddingTestMean
import LambertDigits.Foundations.Analytic.PaperGraphCompressionTail
import LambertDigits.Foundations.Analytic.LiteralPaperSupplyGeometry

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the actual single complex retained
bin is tested at both ξ and iξ. The common threshold precedes h, ℓ, b,
the bin and the two unrelated bounded functions.
-/
theorem paperDirectedBlockMeanUniform :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (f g : ℤ→ℂ), (∀n,‖f n‖≤1) → (∀n,‖g n‖≤1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L^A/2)≤(N:ℝ) →
        uniformAverage (fun x : Fin N =>
          ‖paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ f g
            (a+(x.val:ℤ))‖) ≤
          2*(⌈Real.exp (103*L)⌉₊:ℝ)*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L +
          2*(⌈Real.exp (103*L)⌉₊:ℝ)*Real.exp (4*primeSupplyCount W L)*
            (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L*
              Real.exp (-(2*⌊L⌋₊:ℕ)) := by
  obtain ⟨C₃,hC₃,At,hAt,htail⟩ := paperGraphCompressionTail
  obtain ⟨Am,hAm,hmean⟩ := paperPaddingTestMean
  refine ⟨C₃,hC₃,max At Am,hAt.trans (le_max_left _ _),?_⟩
  intro W hW
  filter_upwards [htail W hW,hmean,
    eventuallyLiteralPaperColumnMasses W (zero_lt_one.trans_le hW)] with L ht hm hmass
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ f g hf hg a N hN
  have hNt : Real.exp (L^At/2)≤(N:ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (le_max_left _ _)) (by norm_num))).trans hN
  have hNm : Real.exp (L^Am/2)≤(N:ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (le_max_right _ _)) (by norm_num))).trans hN
  have hNpos : 0<N := by
    have hn : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hn
  have hξI : ∀d q,‖Complex.I*ξ d q‖≤1 := by
    intro d q
    simpa only [norm_mul,Complex.norm_I,one_mul] using hξ d q
  have hb := paperDirectedBlockAverageBound h l b W L η j hh hL hW hshift ξ f g a N
    hNpos hξ hf hg (fun i => (hmass i).2)
    (Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L)
    (Real.exp (-(2*⌊L⌋₊:ℕ)))
    (2*(⌈Real.exp (103*L)⌉₊:ℝ)*paddingTiltNormalizer (truncatedPaddingSupply L))
    (by positivity)
    (by
      simpa only [Fintype.card_fin] using hm
        (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)) (fun n => star (f n))
        (fun n => by simpa only [norm_star] using hf n) a N hNm)
    (by
      simpa only [Fintype.card_fin] using hm
        (fun i : Fin ⌈Real.exp (103*L)⌉₊ => (i.val:ℤ)) g hg a N hNm)
    (ht h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ a N hNt)
    (ht h l b hh hl hshift hlsmall hL η hη hηone j
      (fun d q => Complex.I*ξ d q) hξI a N hNt)
  convert hb using 1 <;> ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBlockMeanUniform

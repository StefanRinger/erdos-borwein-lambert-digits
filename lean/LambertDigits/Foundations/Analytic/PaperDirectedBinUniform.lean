import LambertDigits.Foundations.Analytic.PaperDirectedBlockEdges
import LambertDigits.Foundations.Analytic.PaperDirectedNormalizedMean

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:directed, the actual retained single complex
bin on the real source T, with its original real denominator.
-/
def paperDirectedBinValue (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (T : ℝ) : ℂ :=
  positivePrefix (fun n => ∑ e : paperDirectedEdges W L,
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
      ((n:ℤ)+paperDirectedStep h W L η j hh hL hW hshift e)) ⌊T⌋₊ / (T:ℂ)

/-- Paper: as:directed, natural-cutoff intermediate with
the exact single-bin saving and a common threshold before every moving parameter.
-/
theorem paperDirectedBinNatUniform :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (F G : ℤ→ℂ), (∀n,‖F n‖≤1) → (∀n,‖G n‖≤1) →
      ∀ (N : ℕ), Real.exp (L^A/2)≤(N:ℝ) →
        ‖positivePrefix (fun n => ∑ e : paperDirectedEdges W L,
          paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
            ((n:ℤ)+paperDirectedStep h W L η j hh hL hW hshift e)) N / (N:ℂ)‖ ≤
          2*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L/L +
              3*Real.exp (-L) := by
  obtain ⟨C₃,hC₃,A,hA,hmean⟩ := paperDirectedNormalizedMeanUniform
  refine ⟨C₃,hC₃,A,hA,?_⟩
  intro W hW
  filter_upwards [hmean W hW,
    eventuallyLiteralPaperColumnMasses W (zero_lt_one.trans_le hW)] with L hm hmass
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ F G hF hG N hN
  let M := ⌈Real.exp (103*L)⌉₊
  let R := h*⌊Real.exp (100*L+1)⌋₊
  let D := Real.exp (4*primeSupplyCount W L)/L*
    (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L
  let r := paperDirectedStep h W L η j hh hL hW hshift
  let c := fun (e : paperDirectedEdges W L) (n : ℕ) =>
    paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n ((n:ℤ)+r e)
  let block := fun t : ℕ =>
    paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ F G (t+1)
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hMp : 0<M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hNp : 0<N := by
    have hn : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hn
  have hD : 0≤D := by dsimp only [D]; positivity
  have hp := paperDirectedPrefixBound r c block M R N hMp hNp L
    (uniformAverage (fun x : Fin N => ‖block x.val‖)) D hLp hD
    (paperDirectedStepBound h W L η j hh hL hW hshift hη hηone)
    (fun n _ => paperDirectedEdgeRow h l b W L η j hh hL hW hshift ξ F G
      hξ hF hG (fun i => (hmass i).2) n)
    (fun t => paperDirectedBlockEqEdges h l b W L η j hh hL hW hshift ξ F G t)
    le_rfl
  have hR : (R:ℝ)≤(h:ℝ)*Real.exp (100*L+1) := by
    dsimp only [R]
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hm' := hm h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ F G hF hG 1 N hN
  dsimp only at hm'
  simp only [add_comm (1:ℤ)] at hm'
  calc
    _ ≤ uniformAverage (fun x : Fin N => ‖block x.val‖)/(L*M) +
        (R:ℝ)/M*D+2*(M:ℝ)/N*D := hp
    _ ≤ uniformAverage (fun x : Fin N => ‖block x.val‖)/(L*M) +
        ((h:ℝ)*Real.exp (100*L+1))/M*D+2*(M:ℝ)/N*D := by
      gcongr
    _ ≤ _ := hm'

/-- Paper: as:directed, the full original single-bin bound
over its real source. No mean, row, matrix, locality or phase assumption remains.
-/
theorem paperDirectedBinUniform :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (F G : ℤ→ℂ), (∀n,‖F n‖≤1) → (∀n,‖G n‖≤1) →
      ∀ (T : ℝ), Real.exp (L^A)≤T →
        ‖paperDirectedBinValue h l b W L η j hh hL hW hshift ξ F G T‖ ≤
          2*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L/L +
              3*Real.exp (-L) := by
  obtain ⟨C₃,hC₃,A,hA,hbin⟩ := paperDirectedBinNatUniform
  refine ⟨C₃,hC₃,A,hA,?_⟩
  intro W hW
  filter_upwards [hbin W hW,eventually_ge_atTop (2:ℝ)] with L hb hlarge
  intro h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ F G hF hG T hT
  obtain ⟨hN,hT1⟩ := paperDirectedRealCutoff L T A hlarge (by omega) hT
  exact (paperDirectedRealDenominator _ T hT1).trans
    (hb h l b hh hl hshift hlsmall hL η hη hηone j ξ hξ F G hF hG ⌊T⌋₊ hN)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBinNatUniform
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBinUniform

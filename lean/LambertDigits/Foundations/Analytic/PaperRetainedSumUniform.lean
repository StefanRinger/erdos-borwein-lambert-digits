import LambertDigits.Foundations.Analytic.PaperRetainedBinIdentity
import LambertDigits.Foundations.Analytic.LiteralRetainedSumBudget

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: as:parametric, the sum of the actual retained
complex bins has the exact exponential saving on the common real source scale.
-/
theorem paperRetainedSumUniform :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 10 ≤ W),
      Real.exp 5 * (Cg / Real.sqrt W) ≤ Real.exp (-1) → ∀ᶠ L : ℝ in atTop,
      ∀ (h ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (hh : 0 < h) (hL : 1 ≤ L)
        (hshift : (h:ℝ) ≤ L^(1/100:ℝ)),
      (ℓ:ℝ) ≤ L^(1/100:ℝ) →
      let J := primeSupplyCount W L
      let η := Real.exp (-(J:ℝ))
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      let Q := truncatedPaddingSupply L
      let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
      ∀ (x : ℝ), Real.exp (L^A) ≤ x →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ‖∑ j ∈ paddingBinIndices L η,
        paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
          (numericalBinEligible L η)
          (paperBinWitnessBad h W L η hh hL (by linarith : 1 ≤ W) hshift)
          j f g ℓ b h (x*Real.exp ((j:ℝ)*η))‖ /
        (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) ≤ 505*η := by
  obtain ⟨Cg,hCg,A,hA,hbins⟩ := paperDirectedBinUniform
  refine ⟨Cg,hCg,A,hA,?_⟩
  intro W hW hchoice
  have hW1 : 1 ≤ W := by linarith
  filter_upwards [hbins W hW1,eventuallyLiteralPaperColumnMasses W (by linarith),
    eventually_bin_error_saving W hW1,eventually_ge_atTop (1:ℝ)]
    with L hb hmass herr hL0
  intro h ℓ _ b hh hL hshift hℓ
  dsimp only
  intro x hx f g hf hg
  let J := primeSupplyCount W L
  let η := Real.exp (-(J:ℝ))
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
  let Q := truncatedPaddingSupply L
  let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
  let S := paddingTiltNormalizer Q
  let V := ∏ j, primeHarmonicMass (P j)
  let bins := paddingBinIndices L η
  let Cbin := 2*S*Real.exp (4*J)*(Cg*Real.sqrt W)^J/L+3*Real.exp (-L)
  let row := fun j => paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
    (numericalBinEligible L η) (paperBinWitnessBad h W L η hh hL hW1 hshift)
    j f g ℓ b h (x*Real.exp ((j:ℝ)*η))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hxp : 0 < x := (Real.exp_pos _).trans_le hx
  have hV : W^J ≤ V := by
    calc
      _ = ∏ j : Fin J, W := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun j _ => (hmass j).1)
  have hS : 1 ≤ S := paddingTiltNormalizer_one_le Q
  have hVp : 0 < V := (pow_pos (by linarith : 0 < W) _).trans_le hV
  have hSV : 0 < S*V := mul_pos (zero_lt_one.trans_le hS) hVp
  have hrow (j : ℤ) (hj : j ∈ bins) : ‖row j‖ ≤ Cbin := by
    have hc := hb h ℓ b.val hh (Nat.pos_of_ne_zero (NeZero.ne ℓ)) hshift hℓ hL
      η hη hηone j (fun d q => dilationPhase f g (q*d))
      (fun d q => dilationPhase_norm_le f g hf hg (q*d))
      (fun z => f z.toNat) (fun z => g z.toNat)
      (fun z => hf.1 z.toNat) (fun z => hg.1 z.toNat)
      (x*Real.exp ((j:ℝ)*η))
      (hx.trans (bin_cutoff_ge L η x hη hxp.le j hj))
    rw [paperRetainedBinIdentity h ℓ b W L η j hj hh hL hW1 hshift hη f g] at hc
    exact hc
  have hsum : ‖∑ j ∈ bins,row j‖ ≤ (bins.card:ℝ)*Cbin := by
    calc
      _ ≤ ∑ j ∈ bins,‖row j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ bins,Cbin := sum_le_sum hrow
      _ = _ := by simp [nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right hsum hSV.le).trans
    (literalRetainedBinBudget S V Cg L W J hS hV hCg.le
      (zero_lt_one.trans_le hL) hW1 hchoice herr bins.card (Nat.cast_nonneg _)
      (paddingBinIndices_card_linear L η hL hη hηone))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperRetainedSumUniform

import LambertDigits.Foundations.Analytic.PaperRetainedSumUniform
import LambertDigits.Foundations.Analytic.PaperProhibitedDeletion
import LambertDigits.Foundations.Analytic.LiteralPaperCenteringLocal
import LambertDigits.Foundations.Analytic.LiteralPaperRetainedMass
import LambertDigits.Foundations.Analytic.LiteralParametricScale

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Paper: as:parametric and eq:as-parametric (Proposition E.3 and
equation (the corresponding statement)), the original fixed-eta correlation estimate with power
rules only on the actual finite prime supplies, SI only on the nonempty
consumed pieces, and the exact printed exponent.
-/
theorem literalParametricCorrelationLocal :
    ∃ (A : ℕ) (W C : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (x B0 : ℝ), 0 < x → L^A ≤ Real.log x → 1 ≤ B0 →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀ (h ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      0 < h → (h:ℝ) ≤ L^(1/100:ℝ) → (ℓ:ℝ) ≤ L^(1/100:ℝ) →
      let η := Real.exp (-(primeSupplyCount W L:ℝ))
      (LiteralCenteringPieceSI W L x B0 η f ∨ LiteralCenteringPieceSI W L x B0 η g) →
      let F := positivePrefix
        (fun n => if (n:ZMod ℓ)=b then f n*g (n+h) else 0) ⌊x⌋₊/(x:ℂ)
      ‖F‖ ≤ C*(1+B0)*η ∧
        ‖F‖ ≤ C*Real.exp 1*(1+B0)*L^(-(1/(1200*W)):ℝ) := by
  obtain ⟨Cg,hCg,Ag,hAg,hretained⟩ := paperRetainedSumUniform
  obtain ⟨Ad,hAd,Cd,hCd,hdeletion⟩ := paperProhibitedDeletion
  obtain ⟨Cc,hCc,hcentering⟩ := literalPaperWeightedCenteringLocal
  obtain ⟨W,hW,hchoice⟩ := exists_fixed_spectral_parameter Cg hCg.le
  let A := max Ag Ad
  let C := 10*Cc+4*Cd+1026
  have hA : 1000 ≤ A := hAg.trans (le_max_left _ _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hW1 : 1 ≤ W := by linarith
  refine ⟨A,W,C,hA,hW,hC,?_⟩
  filter_upwards [hretained W hW hchoice,hdeletion W hW,hcentering W hW,
    literalPaperSuppliesRetainedMass W hW,literalParametricDeletionScale W Cd hW hCd.le,
    eventually_ge_atTop (1:ℝ)] with L hr hd hc hm hds hL
  intro x B0 hxp hxlog hB f g hf hg hfl hgl h ℓ _ b hh hshift hℓ
  dsimp only
  intro hSI
  let J := primeSupplyCount W L
  let η := Real.exp (-(J:ℝ))
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
  let Q := truncatedPaddingSupply L
  let R := boundedPaddingDivisors Q ⌊100*Real.log L⌋₊
  let bins := paddingBinIndices L η
  let bad := paperBinWitnessBad h W L η hh hL hW1 hshift
  let T := fun j : ℤ => x*Real.exp ((j:ℝ)*η)
  let raw := ∑ j ∈ bins,literalNumericalCenteringBin P R
    (numericalBinEligible L η j) f g ℓ b h (T j)
  let ret := ∑ j ∈ bins,paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
    (numericalBinEligible L η) bad j f g ℓ b h (T j)
  let F := positivePrefix
    (fun n => if (n:ZMod ℓ)=b then f n*g (n+h) else 0) ⌊x⌋₊/(x:ℂ)
  let M := paddingTiltNormalizer Q * ∏ j,primeHarmonicMass (P j)
  let S0 := totalPaddingBinMass (primeTupleDivisors P) Q L η
  have hη : 0 < η := Real.exp_pos _
  have hB0 : 0 ≤ B0 := zero_le_one.trans hB
  have hM : 0 < M := by
    apply mul_pos (paddingTiltNormalizer_pos Q)
    apply prod_pos
    intro j _
    exact (by linarith : 0 < W).trans_le (hm.1 j).1
  have hx : Real.exp (L^A) ≤ x := by
    simpa only [Real.exp_log hxp] using Real.exp_le_exp.mpr hxlog
  have hxg : Real.exp (L^Ag) ≤ x :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hL (le_max_left _ _))).trans hx
  have hxd : L^Ad ≤ Real.log x :=
    (pow_le_pow_right₀ hL (le_max_right _ _)).trans hxlog
  have hret := hr h ℓ b hh hL hshift hℓ x hxg f g hf hg
  have hdel := hd h hh hL hshift x hxp hxd f g hf hg ℓ b
  have hcenter := hc A hA x B0 hxp hxlog hB f g hf hg hfl hgl
    h ℓ b hh hshift hℓ hSI
  have hp := paperCenteredPrimeBands_prime (L^(199/200:ℝ)) W J
  have hdisjoint := paperCenteredPrimeBands_disjoint (L^(199/200:ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW1)
  change (∑j∈bins,‖phasedRawBin P R (numericalBinEligible L η j)
      f g ℓ b h (T j)-paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
        (numericalBinEligible L η) bad j f g ℓ b h (T j)‖) / M ≤
      2*((2:ℝ)^J*(Cd/Real.exp (4*J)+L^(-100:ℝ)+Real.exp (-2*W*J))+
        2*Real.exp (-L^(9/10:ℝ))) at hdel
  simp_rw [phasedRawBinEqLiteralCenteredSum P hp hdisjoint] at hdel
  have hdel0 :
      (∑j∈bins,‖literalNumericalCenteringBin P R (numericalBinEligible L η j)
        f g ℓ b h (T j)-paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
          (numericalBinEligible L η) bad j f g ℓ b h (T j)‖) / M ≤
      2*((Cd+4)*η) := hdel.trans (mul_le_mul_of_nonneg_left hds (by norm_num))
  have hdel1 : ‖raw-ret‖ ≤ M*(2*(Cd+4)*η) := by
    calc
      _ = ‖∑j∈bins,(literalNumericalCenteringBin P R (numericalBinEligible L η j)
        f g ℓ b h (T j)-paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
          (numericalBinEligible L η) bad j f g ℓ b h (T j))‖ := by rw [sum_sub_distrib]
      _ ≤ ∑j∈bins,‖literalNumericalCenteringBin P R (numericalBinEligible L η j)
        f g ℓ b h (T j)-paperFreeRetainedPhasedBin P R Q η L (Real.exp (4*J)) W
          (numericalBinEligible L η) bad j f g ℓ b h (T j)‖ := norm_sum_le _ _
      _ ≤ _ := by convert (div_le_iff₀ hM).mp hdel0 using 1 <;> ring
  have hret1 : ‖ret‖ ≤ M*(505*η) := by
    convert (div_le_iff₀ hM).mp hret using 1 <;> ring
  have hcb := literalParametricCenteringScale L W h ℓ hL hW hshift hℓ
  have hcb' := mul_le_mul_of_nonneg_left hcb (show 0 ≤ 1+B0 by positivity)
  have hxi := reciprocal_cutoff_saving L W x A hL hW1 (by omega) hx
  have hce : η+1/x+(1+B0)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)
      ≤ (5+3*B0)*η := by nlinarith only [hcb',hxi]
  have hcenter1 : ‖raw-(S0:ℂ)*F‖ ≤ M*(Cc*(5+3*B0)*η) := by
    calc
      _ ≤ Cc*M*(η+1/x+(1+B0)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)) := hcenter
      _ ≤ Cc*M*((5+3*B0)*η) := mul_le_mul_of_nonneg_left hce (by positivity)
      _ = _ := by ring
  have hfirst := literalCorrelationThreePieces raw ret F M S0
    (Cc*(5+3*B0)*η) (2*(Cd+4)*η) (505*η) hM hm.2.2.1
    hcenter1 hdel1 hret1
  have hbound : ‖F‖ ≤ C*(1+B0)*η := by
    apply hfirst.trans
    have hcoeff : 2*(Cc*(5+3*B0)+2*(Cd+4)+505) ≤ C*(1+B0) := by
      dsimp only [C]
      nlinarith only [mul_nonneg hCc.le hB0,mul_nonneg hCd.le hB0,hB0]
    calc
      _ = (2*(Cc*(5+3*B0)+2*(Cd+4)+505))*η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hη.le
  refine ⟨hbound,?_⟩
  calc
    _ ≤ C*(1+B0)*η := hbound
    _ ≤ C*(1+B0)*(Real.exp 1*L^(-(1/(1200*W)):ℝ)) :=
      mul_le_mul_of_nonneg_left (literalParametricExactPowerSaving L W hL (by linarith))
        (by positivity)
    _ = _ := by ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalParametricCorrelationLocal

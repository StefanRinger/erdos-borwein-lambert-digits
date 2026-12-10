import LambertDigits.Foundations.Analytic.LiteralCenteringFinite
import LambertDigits.Foundations.Analytic.LiteralPaperCenteringBins

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:centering, the exact finite full-bin error
and the proved centered remainder have the printed absolute error shape.
-/
theorem centeringErrorAbsorption {C η x D h : ℝ}
    (hC:0≤C) (hη:0≤η) (hx:0<x) (hD:0≤D) (hh:0≤h) :
    2*η+1/x+101*(C*(2*h+1)*D) ≤
      (2+202*C)*(η+1/x+(1+h)*D) := by
  have hK : 101*(C*(2*h+1)*D) ≤ (202*C)*((1+h)*D) := by
    nlinarith only [mul_nonneg hC hD]
  have hE : 0≤η+1/x := by positivity
  have hT : 0≤(1+h)*D := by positivity
  calc
    _ ≤ 2*(η+1/x)+(202*C)*((1+h)*D) := by
      nlinarith only [hK,one_div_nonneg.mpr hx.le]
    _ ≤ (2+202*C)*(η+1/x)+(2+202*C)*((1+h)*D) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) hE)
        (mul_le_mul_of_nonneg_right (by linarith) hT)
    _ = _ := by ring

/-- Paper: as:centering, the full absolute complex
weighted-centering estimate for the actual half-open paper supplies.
No centering premise remains. The common constant is chosen before W,
all allowed h and ℓ, both functions, the real source and the bin width.
-/
theorem literalPaperWeightedCenteringGeneral :
    ∃ C : ℝ, 0<C ∧ ∀W:ℝ, 1≤W → ∀ᶠL:ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      let Q := truncatedPaddingSupply L
      ∀x B₀ η:ℝ, Real.exp (L^(1000:ℝ))≤x → 0≤B₀ → 0<η → η<Real.log 2 →
      ∀f g:ℕ→ℂ, UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀h ℓ:ℕ, ∀[NeZero ℓ], ∀b:ZMod ℓ,
        0<h → (h:ℝ)≤L^(1/100:ℝ) → (ℓ:ℝ)≤L^(1/100:ℝ) →
        (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖(∑j∈paddingBinIndices L η,
        phasedRawBin P (boundedPaddingDivisors Q ⌊100*Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x*Real.exp ((j:ℝ)*η))) -
        (totalPaddingBinMass (primeTupleDivisors P) Q L η:ℂ)*
          (positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊/(x:ℂ))‖ ≤
        C*(paddingTiltNormalizer Q * ∏j,primeHarmonicMass (P j))*
          (η+1/x+(1+B₀)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)) := by
  obtain ⟨C_R,hCR,hcenter⟩ := literalPaperCenteringBins
  refine ⟨2+202*C_R,by positivity,?_⟩
  intro W hW
  filter_upwards [hcenter W hW,eventually_ge_atTop (1:ℝ)] with L hcore hL
  dsimp only
  let J := primeSupplyCount W L
  let A := L^(199/200:ℝ)
  let P := paperCenteredPrimeBands A W J
  let Q := truncatedPaddingSupply L
  intro x B₀ η hx hB hη hηlog f g hf hg hfl hgl h ℓ _ b hh hhs hℓs hSI
  have hxp : 0<x := (Real.exp_pos _).trans_le hx
  have hℓ : 0<ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hp : ∀j,∀p∈P j,p.Prime := paperCenteredPrimeBands_prime A W J
  have hd : ∀j k,k≠j → Disjoint (P j) (P k) :=
    paperCenteredPrimeBands_disjoint A W J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hQ : ∀p∈Q,p.Prime := fun p hp => truncatedPaddingSupply_prime hp
  let K := ((ℓ:ℝ)*C_R*(1+B₀)*(2*(h:ℝ)+1))*η⁻¹*(2:ℝ)^J*L^(-1/20:ℝ)
  have hunit : ∀d∈primeTupleDivisors P,
      ∀q∈boundedPaddingDivisors Q ⌊100*Real.log L⌋₊,IsUnit ((q*d:ℕ):ZMod ℓ) := by
    intro d hd q hq
    exact (literalPaperDivisorDilationData L W hL hW f hfl ℓ hℓ hℓs d q _ hd hq).2.2
  have hlocal (v:ℕ→ℂ) (hv:literalSupplyPowers W L v) : ∀d∈primeTupleDivisors P,
      ∀q∈boundedPaddingDivisors Q ⌊100*Real.log L⌋₊,LocalUnitPowers v (q*d) := by
    intro d hd q hq
    exact (literalPaperDivisorDilationData L W hL hW v hv ℓ hℓ hℓs d q _ hd hq).2.1
  have hb := hcore x B₀ η hx hB hη hηlog f g hf hg hfl hgl h ℓ b hh hhs hℓs hSI
  have hbound := literalWeightedCenteringFinite P hp hd Q hQ L η x K hL hxp hη
    f g hf hg ℓ b h hunit (hlocal f hfl) (hlocal g hgl) (by
      convert hb using 1 <;> dsimp only [K] <;> ring)
  apply hbound.trans
  let D := (1+B₀)*(ℓ:ℝ)*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)
  have hD : 0≤D := by dsimp only [D]; positivity
  have hscalar := centeringErrorAbsorption hCR.le hη.le hxp hD
    (Nat.cast_nonneg h)
  have hSV : 0≤paddingTiltNormalizer Q * ∏j,primeHarmonicMass (P j) := by
    apply mul_nonneg (paddingTiltNormalizer_pos Q).le
    apply prod_nonneg
    intro j _
    unfold primeHarmonicMass
    positivity
  have hscale := mul_le_mul_of_nonneg_left hscalar hSV
  convert hscale using 1 <;> dsimp only [K,D] <;> ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.centeringErrorAbsorption
#print axioms LambertDigits.Foundations.Analytic.literalPaperWeightedCenteringGeneral

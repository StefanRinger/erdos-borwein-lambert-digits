import LambertDigits.Rates.Pisot.Arithmetic.FrameBudget
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryTransport
import LambertDigits.Rates.Parry.IntegratedSelection

/-! Assembling the genuine arithmetic frame and its finite gain. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Averages.MatrixCore LambertDigits.Normality.Divergence.Pisot
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {a q : ℕ}

/-- Genuine integrated F1, with only the actual retained-gain inequality
left as a separate input for its independently proved coverage theorem. -/
theorem integrated_frame_rate_of_actual_gain (d : MStarDataDiv a) (padding bottom : ℝ)
    (hpadding : 0≤padding) (hbottom : 0<bottom)
    {A : Matrix (Fin q) (Fin q) ℤ} {β B ρ : ℝ} (hA : IsPisotMatrix A β)
    (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    (hforward : 4≤padding*(d.tailExponent*log β))
    (hbackward : 4≤padding*(d.tailExponent*(-log ρ)))
    (v w : Fin q→ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v=β • v)
    (hdecay : ∀ j,‖(integerMatrixEquiv A hA.det_ne_zero^j) w‖≤B*ρ^j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m,torusQuotient
      (bilateralFullPoint β d.coeff v (fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w) m)=
        (integerTorusEndomorphism A)^[m] x)
    (J : ℕ) (hJ : 0<J) (G : CubeExchangeGeometry A β v J hJ)
    {κ c₀ : ℝ} (hk : 2≤κ) (hc₀ : 0<c₀)
    (htype : ∀ p : ℤ,∀ r : ℕ,1≤r→
      c₀*(r:ℝ)^(-κ)≤|multiplicativeAngle a β-(p:ℝ)/r|)
    {CG : ℝ} (hCG : 0<CG)
    (hgain : ∀ᶠ Y in atTop,
      let S:=multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y
      (1-CG*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))*(S.M:ℝ)*S.ell*logb 2 β≤S.middleGain) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y in atTop,
      let S:=multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (quantitativeMatrixAlphabetK hA J S.ell:ℝ)/S.ell-
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
            (cubeFrameSymbols A J hJ x) S.ell (S.N (Y:ℝ)/(r.val:ℝ))/S.ell))/(S.M:ℝ))≤
        C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  letI : IsProbabilityMeasure (cubeThetaMeasure q J):=cubeThetaMeasure_isProbabilityMeasure q hJ
  let kernel := fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w
  obtain ⟨C,hC,herror⟩:=natFrameworkScale_error_budget d padding bottom hA v kernel κ J hJ hCG
  refine ⟨C,hC,?_⟩
  have halph:=quantitativeMatrixAlphabetK_spec hA J hJ
  filter_upwards [herror,hgain,
    natFrameworkScale_source_fields d padding bottom hpadding A β v kernel κ J hJ,
    natFrameworkScale_gain_nonneg d padding bottom A hA.1 (by linarith : 0<κ) v kernel J hJ,
    natFrameworkScale_atom_bound d padding bottom hpadding hbottom G hA.1 hk hc₀ htype kernel,
    natFrameworkScale_recovery_exponential d padding bottom hpadding hA hB hρ0 hρ1
      hforward hbackward v w hv hdecay x hfull κ J hJ,
    multiplicative_mean_remainder_entropy_explicit_rate d padding hpadding,
    LambertDigits.Rates.Arithmetic.two_Q_le_N_eventually d,
    d.wordLengthNat_tendsto.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ)]
      with Y he hg hs hnonneg hatom hrec hrest hAP hell hY
  dsimp only
  let S:=multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
  let names:=cubeFrameSymbols A J hJ x
  let alph:=cubeFrameAlphabet A J hJ S.ell
  let K:=quantitativeMatrixAlphabetK hA J S.ell
  have hcard : ∀ θ,(alph θ).card≤K:=halph.2.1 S.ell
  have hnames : ∀ θ m,name (names θ) S.ell m∈alph θ:=
    fun θ m=>cubeFrameSymbols_word_mem_alphabet A J hJ x θ S.ell m
  have hmeas : ∀ m,Measurable (fun θ=>names θ m):=measurable_cubeFrameSymbols A J hJ x
  have hmodel : ∀ θ s w z r,S.modelName θ s w z r∈alph θ:=
    natFrameworkScale_model_alphabet d padding bottom A β v kernel κ J hJ Y
  have hmmeas : ∀ s w z r j,Measurable (fun θ=>S.modelName θ s w z r j):=
    multiplicative_model_name_measurable d padding A β v kernel J hJ Y
  have hI:=S.entropy_families_integrable (cubeThetaMeasure q J) names hmeas alph K hcard
    hs.1 hs.2.1 hmodel hnames hmmeas
  have hD : 0<S.D:=LambertDigits.Rates.Arithmetic.D_pos d Y
  have hell' : 0<S.ell:=hell
  have hN : 2*(frameworkModulus S.D:ℝ)≤S.N (Y:ℝ):=by
    have hAPr : (2:ℝ)*(LambertDigits.Rates.Arithmetic.Q d Y:ℝ)≤(LambertDigits.Rates.Arithmetic.N d Y:ℝ):=by exact_mod_cast hAP
    simpa only [S,multiplicativeNatFrameworkScale,FrameworkScale.N,modulus_eq_active,
      multiplicativeD,LambertDigits.Rates.Arithmetic.N,Nat.cast_mul,framework_modulus_eq_dilation_crt_modulus,
      LambertDigits.Rates.Arithmetic.Q] using hAPr
  have hM : (0:ℝ)<S.M:=by exact_mod_cast dilations_card_pos hD
  have hL : (0:ℝ)<S.ell:=by exact_mod_cast hell'
  have hQ2 : S.meanRemainderEntropy≤
      (LambertDigits.Rates.Arithmetic.remainderRateConstant 104*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))*S.M*S.ell:=by
    have hh:=(div_le_iff₀ (mul_pos hM hL)).mp hrest
    change multiplicativeMeanRemainderEntropy d padding Y≤_ at hh ⊢
    convert hh using 1 <;> ring
  have hQ3 : S.reconstructionCost (cubeThetaMeasure q J) names≤
      (3*exp (-LambertDigits.Rates.Arithmetic.lambda d Y))*S.M*S.ell:=by
    convert hrec using 1 <;> ring
  have hbound:=LambertDigits.Rates.Parry.integrated_frame_mean_deficit (cubeThetaMeasure q J) S
    names alph K hcard hnames hmeas hD hell' (by exact_mod_cast hY)
    hs.1 hs.2.1 hN hs.2.2.1
    (natFrameworkScale_remainder_mem d padding bottom A β v kernel κ J hJ Y)
    hmodel hnonneg hatom hI.2.1 hI.2.2
    (h:=logb 2 β) (δ:=4/LambertDigits.Rates.Arithmetic.lambda d Y^4)
    (εW:=LambertDigits.Rates.Arithmetic.remainderRateConstant 104*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))
    (εR:=3*exp (-LambertDigits.Rates.Arithmetic.lambda d Y))
    (εG:=CG*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)) hs.2.2.2.2 hQ2 hQ3 hg
  exact hbound.trans he

end LambertDigits.Rates.Pisot.Arithmetic

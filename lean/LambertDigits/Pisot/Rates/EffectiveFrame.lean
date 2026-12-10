import LambertDigits.Pisot.Rates.EffectiveFrameError
import LambertDigits.Pisot.Rates.EffectiveSourceFields
import LambertDigits.Rates.Parry.IntegratedSelection

/-! # The finite Pisot frame with explicit source and error budgets -/

noncomputable section
open Finset Real MeasureTheory LambertDigits.Normality.Divergence LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Foundations.Entropy LambertDigits.Rates LambertDigits.Rates.Pisot
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- `thm:rate-pisot`: the finite entropy frame, with the
actual signed source and explicit remainder and alphabet budgets.
The three displayed geometric inputs are ordinary finite inequalities.
-/
theorem integrated_frame_deficit_of_bounds (d : MStarDataDiv a) (padding bottom : ℝ)
    (hpadding : 0 ≤ padding) (hβ : 1 < β) (D : StableEigenlinesDecomposition A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (CG : ℝ) (Y : ℕ)
    (hrestMass : signedRemainderMassThreshold d padding ≤ lambda d Y)
    (hframeMass : frameErrorMassThreshold d padding D J ≤ lambda d Y)
    (hnonneg : let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ∀ s w e, 0 ≤ S.gain s w e)
    (hatom : let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      ∀ θ s w c e,
        (∑' ω, if S.modelName θ s w (S.zStar s ω) = c ∧
          S.eta s w (S.zStar s ω) = e then S.p s ω else 0) ≤
        (∑' ω, if S.eta s w (S.zStar s ω) = e then S.p s ω else 0)*
          (2 : ℝ)^(-S.gain s w e))
    (hrec : let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      S.reconstructionCost (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ x) ≤
        (3*exp (-lambda d Y))*(S.M : ℝ)*S.ell)
    (hgain : let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
      (1-CG*budgetWeight (nu d Y))*(S.M : ℝ)*S.ell*logb 2 β ≤ S.middleGain) :
    let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
    ((∑ r : ↥(dilations S.D),
      (logb 2 (spectralAlphabet D J S.ell : ℝ)/S.ell-
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ x) S.ell (S.N (Y : ℝ)/(r.val : ℝ))/S.ell))/(S.M : ℝ)) ≤
      frameErrorCoefficient D J CG*budgetWeight (nu d Y) := by
  letI : IsProbabilityMeasure (cubeThetaMeasure q J) := cubeThetaMeasure_isProbabilityMeasure q hJ
  have ha : signedArithmeticMassThreshold d padding ≤ lambda d Y :=
    (le_max_left _ _).trans hrestMass
  have haOld := signed_arithmetic_old_tests d padding Y ha
  have hs := frame_source_fields_of_mass d padding bottom hpadding A β v kernel κ J hJ Y ha
  have hrest := (signed_remainder_rate_of_mass d hpadding Y hrestMass).2
  have hAP := LambertDigits.Rates.Effective.two_modulus_le_sample d 2 Y haOld
  have hell : 0 < ell d Y := by have := LambertDigits.Rates.Effective.word_length_ge_two d Y; omega
  have hY : 2 ≤ Y := by
    have hh := (lambda_large_scale d Y (LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y haOld)).1
    omega
  dsimp only
  let S := multiplicativeNatFrameworkScale d padding bottom A β v kernel κ J hJ Y
  let names := cubeFrameSymbols A J hJ x
  let alph := cubeFrameAlphabet A J hJ S.ell
  let K := spectralAlphabet D J S.ell
  have hcard : ∀ θ, (alph θ).card ≤ K := spectralAlphabet_card hβ D J hJ S.ell
  have hnames : ∀ θ m, name (names θ) S.ell m ∈ alph θ :=
    fun θ m => cubeFrameSymbols_word_mem_alphabet A J hJ x θ S.ell m
  have hmeas : ∀ m, Measurable (fun θ => names θ m) := measurable_cubeFrameSymbols A J hJ x
  have hmodel : ∀ θ s w z r, S.modelName θ s w z r ∈ alph θ :=
    natFrameworkScale_model_alphabet d padding bottom A β v kernel κ J hJ Y
  have hmmeas : ∀ s w z r j, Measurable (fun θ => S.modelName θ s w z r j) :=
    multiplicative_model_name_measurable d padding A β v kernel J hJ Y
  have hI := S.entropy_families_integrable (cubeThetaMeasure q J) names hmeas alph K hcard
    hs.1 hs.2.1 hmodel hnames hmmeas
  have hD : 0 < S.D := D_pos d Y
  have hell' : 0 < S.ell := hell
  have hN : 2*(frameworkModulus S.D : ℝ) ≤ S.N (Y : ℝ) := by
    have hh : (2 : ℝ)*(Q d Y : ℝ) ≤ (N d Y : ℝ) := by exact_mod_cast hAP
    simpa only [S, multiplicativeNatFrameworkScale, FrameworkScale.N, modulus_eq_active,
      multiplicativeD, N, Nat.cast_mul, framework_modulus_eq_dilation_crt_modulus, Q] using hh
  have hM : (0 : ℝ) < S.M := by exact_mod_cast dilations_card_pos hD
  have hL : (0 : ℝ) < S.ell := by exact_mod_cast hell'
  have hQ2 : S.meanRemainderEntropy ≤
      (LambertDigits.Rates.Effective.explicitRemainderConstant*budgetWeight (nu d Y))*S.M*S.ell := by
    have hh := (div_le_iff₀ (mul_pos hM hL)).mp hrest
    change multiplicativeMeanRemainderEntropy d padding Y ≤ _ at hh ⊢
    convert hh using 1 <;> ring
  have hbound := LambertDigits.Rates.Parry.integrated_frame_mean_deficit (cubeThetaMeasure q J) S
    names alph K hcard hnames hmeas hD hell' (by exact_mod_cast hY)
    hs.1 hs.2.1 hN hs.2.2.1
    (natFrameworkScale_remainder_mem d padding bottom A β v kernel κ J hJ Y)
    hmodel hnonneg hatom hI.2.1 hI.2.2
    (h := logb 2 β) (δ := 4/lambda d Y^4)
    (εW := LambertDigits.Rates.Effective.explicitRemainderConstant*budgetWeight (nu d Y))
    (εR := 3*exp (-lambda d Y)) (εG := CG*budgetWeight (nu d Y))
    hs.2.2.2.2 hQ2 hrec hgain
  exact hbound.trans (frame_error_of_mass d padding bottom hβ D v kernel κ J hJ CG Y hframeMass)

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.integrated_frame_deficit_of_bounds

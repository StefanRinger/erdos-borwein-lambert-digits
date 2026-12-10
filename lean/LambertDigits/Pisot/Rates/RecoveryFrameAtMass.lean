import LambertDigits.Pisot.Rates.RecoveryModelIdentity
import LambertDigits.Pisot.Rates.RecoveryEntropyAtMass
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryTransport

/-! # Exact recovery transport for the actual frame at explicit mass

`thm:rate-pisot`: every probability law, source coordinate and
retained common cut is the original one from the finite arithmetic model.
-/

noncomputable section
open Finset Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages.MatrixCore
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The concrete coupled model point is exactly the retained cut. -/
theorem model_point_eq_cut_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (hpadding : 0≤padding) (β : ℝ)
    (v : Fin q→ℝ) (kernel : ℕ→Fin q→ℝ)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding≤lambda d Y)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ)
    (hω : multiplicativeMassNat d padding Y s ω≠0)
    (r : multiplicativeDilation d padding Y) :
    multiplicativeModelPoint d padding β v kernel Y s
      (multiplicativeWNat d padding Y s ω) (multiplicativeZNat d padding Y s ω) r=
      bilateralTruncatedPoint β d.coeff v kernel
        (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeSourceNat d padding Y s ω))
        (multiplicativeEll d padding Y+multiplicativeH d padding Y) (multiplicativeH d padding Y) := by
  rw [congrFun (multiplicative_model_point_at_source d padding β v kernel Y s ω) r]
  exact model_vector_at_arithmetic_of_mass d hpadding β v kernel Y hmass s _
    (multiplicative_source_nat_mem_of_mass d padding (signed_model_of_mass d hpadding Y hmass s) hω) r

/-- The actual frame reconstruction names equal the common-cut names. -/
theorem reconstructed_names_eq_code_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (bottom : ℝ) (hpadding : 0≤padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q→ℝ) (κ : ℝ) (J : ℕ) (hJ : 0<J)
    (Y : ℕ) (hmass : signedArithmeticMassThreshold d padding≤lambda d Y)
    (θ : CubeTheta q J) (z : Fin (frameworkModulus (multiplicativeD d padding Y)) × ℕ)
    (hz : multiplicativeMixedMass d padding Y z≠0) :
    (multiplicativeNatFrameworkScale d padding bottom A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y).reconstructedNames θ z=
      cubeArrayCode (recoveryTruncatedCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
        β d.coeff v w J hJ Y θ (multiplicativeMixedSource d padding Y z)) := by
  have hpoint := model_point_eq_cut_of_mass d hpadding β v
    (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) Y hmass
  have hω : multiplicativeMassNat d padding Y z.1 z.2 ≠ 0 := by
    intro hzero
    apply hz
    change multiplicativeMassNat d padding Y z.1 z.2 /
      (frameworkModulus (multiplicativeD d padding Y) : ℝ) = 0
    rw [hzero, zero_div]
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    ((integerTorusEndomorphism A)^[0 + k.val]
      (torusQuotient (multiplicativeModelPoint d padding β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) Y z.1
        (multiplicativeWNat d padding Y z.1 z.2)
        (multiplicativeZNat d padding Y z.1 z.2) r)))) = _
  rw [zero_add, hpoint z.1 z.2 hω r,
    integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero]
  rfl

/-- The exact finite original source law, at the explicit mass. -/
theorem mixed_source_samples_mass_of_mass {a : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (hpadding : 0≤padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding≤lambda d Y) :
    imageMass (multiplicativeMixedMass d padding Y) (multiplicativeMixedSource d padding Y)=
      samplesMass (recoverySourceSample d padding Y) := by
  have hpoint := LambertDigits.Normality.Divergence.Pisot.image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (multiplicativeMassNat d padding Y) (multiplicative_mass_nat_nonneg d padding Y)
    (multiplicative_mass_nat_has_sum d padding Y) (multiplicativeSourceNat d padding Y)
    (fun s => multiplicative_source_nat_uniform d padding Y s
      (signed_model_of_mass d hpadding Y hmass s))
  have hS := recovery_source_geometry_of_mass d hpadding Y hmass
  change imageMass (uniformMixedMass (multiplicativeMassNat d padding Y))
    (fun z => multiplicativeSourceNat d padding Y z.1 z.2)=_ at hpoint
  change imageMass (uniformMixedMass (multiplicativeMassNat d padding Y))
    (fun z => multiplicativeSourceNat d padding Y z.1 z.2)=_
  rw [hpoint]
  funext n
  rw [samplesMass,hS.1,hS.2.1,modulus_eq_active]
  by_cases hn : n∈LambertDigits.Arithmetic.Model.sample (multiplicativeN d padding Y)
  · exact (ite_eq_left hn).symm
  · simp [LambertDigits.Arithmetic.Model.pointMass,hn]

/-- Exact equality between the frame's cost and the finite M3 integral. -/
theorem reconstruction_cost_eq_of_mass {a q : ℕ} (d : MStarDataDiv a)
    {padding : ℝ} (bottom : ℝ) (hpadding : 0≤padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q→ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) m)=
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0<J) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding≤lambda d Y) :
    (multiplicativeNatFrameworkScale d padding bottom A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y).reconstructionCost
        (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ x)=
      ∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
        (recoveryTruncatedCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
          β d.coeff v w J hJ Y θ)
        (recoveryTrueCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
          β d.coeff v w J hJ Y θ) ∂cubeThetaMeasure q J := by
  have hrec := reconstructed_names_eq_code_of_mass d bottom hpadding hA v w κ J hJ Y hmass
  have hsource := mixed_source_samples_mass_of_mass d hpadding Y hmass
  apply integral_congr_ae
  filter_upwards [] with θ
  let U := recoveryTruncatedCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w J hJ Y θ
  let V := recoveryTrueCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w J hJ Y θ
  let source := multiplicativeMixedSource d padding Y
  let p := multiplicativeMixedMass d padding Y
  have he : conditionalEntropyBit p
      ((multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y).reconstructedNames θ)
      ((multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y).trueNames
          (cubeFrameSymbols A J hJ x) θ) =
      conditionalEntropyBit p (fun z => cubeArrayCode (U (source z)))
        (fun z => cubeArrayCode (V (source z))) := by
    apply LambertDigits.Examples.Poisson.conditional_entropy_bit_congr_support
    · exact hrec θ
    · intro z hz
      exact natFrameworkScale_true_names_eq_code d padding bottom hA v w x hfull κ J hJ Y θ z
  change conditionalEntropyBit p _ _ = _
  rw [he, conditional_entropy_bit_cube_array_code
    (multiplicative_mixed_mass_nonneg d padding Y) (multiplicative_mixed_mass_has_sum d padding Y)]
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d padding Y).summable
    source (recoverySourceSample d padding Y) hsource U V

/-- `thm:rate-pisot`: complete finite recovery bound for the
actual optimized frame at an explicit active-mass threshold.
-/
theorem natFrameworkScale_recovery_of_mass {a q : ℕ}
    (d : MStarDataDiv a) {padding : ℝ} (bottom : ℝ) (hpadding : 0≤padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β B ρ : ℝ} (hA : IsPisotMatrix A β)
    (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    (hforward : 4≤padding*(d.tailExponent*log β))
    (hbackward : 4≤padding*(d.tailExponent*(-log ρ)))
    (v w : Fin q→ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v=β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero^j) w‖≤B*ρ^j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) m)=
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0<J) (Y : ℕ)
    (hmass : recoveryMassThreshold d β B ρ padding v J≤lambda d Y) :
    let S := multiplicativeNatFrameworkScale d padding bottom A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y
    S.reconstructionCost (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ x)≤
      (S.M:ℝ)*(S.ell:ℝ)*(3*exp (-lambda d Y)) := by
  have harith : signedArithmeticMassThreshold d padding≤lambda d Y :=
    (le_max_left _ _).trans hmass
  have heq := reconstruction_cost_eq_of_mass d bottom hpadding hA v w x hfull κ J hJ Y harith
  have hh := recovery_entropy_of_mass d hpadding (u:=d.coeff) (fun _ _=>rfl)
    (integerMatrixEquiv A hA.det_ne_zero) hA.1 hB hρ0 hρ1 hforward hbackward
    hv w hdecay J hJ Y hmass
  dsimp only
  rw [heq]
  exact hh.1

#print axioms model_point_eq_cut_of_mass
#print axioms reconstructed_names_eq_code_of_mass
#print axioms mixed_source_samples_mass_of_mass
#print axioms reconstruction_cost_eq_of_mass
#print axioms natFrameworkScale_recovery_of_mass
end LambertDigits.Pisot.Rates

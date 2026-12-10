import LambertDigits.Rates.Pisot.Arithmetic.FrameScale
import LambertDigits.Rates.Pisot.Arithmetic.NamesArithmetic
import LambertDigits.Rates.Pisot.Arithmetic.SourceMixture
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryRate
import LambertDigits.Pisot.Transfer.ActiveArrayCode
import LambertDigits.Pisot.Transfer.GeneralEigenbasis
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.EntropyAdapter

/-! # Exact optimized recovery transport on the genuine coupled source -/
noncomputable section
open Finset Filter MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages.MatrixCore
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical BigOperators Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Exact recovery transport on the actual coupled arithmetic source. -/
theorem multiplicative_source_nat_mem_of_mass {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    {Y : ℕ} {s : Fin (frameworkModulus (multiplicativeD d padding Y))}
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) {ω : ℕ}
    (hω : multiplicativeMassNat d padding Y s ω ≠ 0) :
    multiplicativeSourceNat d padding Y s ω ∈
      apClass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s.val := by
  by_contra hn
  have hn' : multiplicativeSourceNat d padding Y s ω ∉
      residueClassesSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s := by
    rwa [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  let E := {q : ℕ | multiplicativeSourceNat d padding Y s q = multiplicativeSourceNat d padding Y s ω}
  have hs := (multiplicative_mass_nat_has_sum d padding Y s).summable.indicator E
  have hh := hs.le_tsum ω (fun q _ => Set.indicator_nonneg
    (fun r _ => multiplicative_mass_nat_nonneg d padding Y s r) q)
  have hle : multiplicativeMassNat d padding Y s ω ≤
      imageMass (multiplicativeMassNat d padding Y s) (multiplicativeSourceNat d padding Y s)
        (multiplicativeSourceNat d padding Y s ω) := by
    simp only [E, Set.indicator_apply, Set.mem_setOf_eq, if_true] at hh
    apply hh.trans_eq
    unfold imageMass
    apply tsum_congr
    intro q
    split_ifs <;> rfl
  rw [multiplicative_source_nat_uniform d padding Y s hK, uniformMass, if_neg hn'] at hle
  exact hω (le_antisymm hle (multiplicative_mass_nat_nonneg d padding Y s ω))

/-- Exact recovery transport on the actual coupled arithmetic source. -/
theorem eventually_multiplicative_model_point_eq_cut {a q : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (hpadding : 0 ≤ padding) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)), ∀ ω : ℕ,
      multiplicativeMassNat d padding Y s ω ≠ 0 → ∀ r : multiplicativeDilation d padding Y,
        multiplicativeModelPoint d padding β v kernel Y s
          (multiplicativeWNat d padding Y s ω) (multiplicativeZNat d padding Y s ω) r =
        bilateralTruncatedPoint β d.coeff v kernel
          (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeSourceNat d padding Y s ω))
          (multiplicativeEll d padding Y + multiplicativeH d padding Y) (multiplicativeH d padding Y) := by
  filter_upwards [eventually_multiplicative_model d padding hpadding,
    eventually_multiplicative_model_vector_at_arithmetic d padding hpadding β v kernel]
    with Y hK hpoint s ω hω r
  rw [congrFun (multiplicative_model_point_at_source d padding β v kernel Y s ω) r]
  exact hpoint s (multiplicativeSourceNat d padding Y s ω)
    (multiplicative_source_nat_mem_of_mass d padding (hK s) hω) r

/-- The frame's true names are the genuine full-orbit cube array. -/
theorem natFrameworkScale_true_names_eq_code {a q : ℕ} (d : MStarDataDiv a)
    (padding bottom : ℝ) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (Y : ℕ) (θ : CubeTheta q J)
    (z : Fin (frameworkModulus (multiplicativeD d padding Y)) × ℕ) :
    (multiplicativeNatFrameworkScale d padding bottom A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y).trueNames
        (cubeFrameSymbols A J hJ x) θ z =
      cubeArrayCode (recoveryTrueCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
        β d.coeff v w J hJ Y θ (multiplicativeMixedSource d padding Y z)) := by
  let T := integerTorusEndomorphism A
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    (T^[LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource d padding Y z) + k.val] x)) = _
  apply congrArg cubeSymbolCode
  apply congrArg (cubeLabel J hJ θ.val)
  change _ = torusQuotient ((integerMatrixEquiv A hA.det_ne_zero ^ k.val)
    (bilateralFullPoint β d.coeff v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w)
      (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource d padding Y z))))
  rw [← integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero,
    hfull, ← Function.iterate_add_apply, Nat.add_comm]

/-- The frame's modeled names are the literal retained bilateral cut. -/
theorem natFrameworkScale_reconstructed_names_eq_code {a q : ℕ}
    (d : MStarDataDiv a) (padding bottom : ℝ) (hpadding : 0 ≤ padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℕ in atTop, ∀ θ : CubeTheta q J,
      ∀ z : Fin (frameworkModulus (multiplicativeD d padding Y)) × ℕ,
        multiplicativeMixedMass d padding Y z ≠ 0 →
        (multiplicativeNatFrameworkScale d padding bottom A β v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y).reconstructedNames θ z =
        cubeArrayCode (recoveryTruncatedCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
          β d.coeff v w J hJ Y θ (multiplicativeMixedSource d padding Y z)) := by
  filter_upwards [eventually_multiplicative_model_point_eq_cut d padding hpadding β v
    (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w)] with Y hpoint θ z hz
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

/-- The true common-source reconstruction cost is exactly the proved M3 cost. -/
theorem natFrameworkScale_reconstruction_cost_eq {a q : ℕ}
    (d : MStarDataDiv a) (padding bottom : ℝ) (hpadding : 0 ≤ padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℕ in atTop,
      (multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y).reconstructionCost
          (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ x) =
      ∫ θ, conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y))
        (recoveryTruncatedCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
          β d.coeff v w J hJ Y θ)
        (recoveryTrueCubeArray d padding (integerMatrixEquiv A hA.det_ne_zero)
          β d.coeff v w J hJ Y θ) ∂cubeThetaMeasure q J := by
  filter_upwards [natFrameworkScale_reconstructed_names_eq_code
    d padding bottom hpadding hA v w κ J hJ,
    eventually_multiplicative_mixed_source_samples_mass d padding hpadding] with Y hrec hsource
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

/-- Q3: the actual optimized frame has
reconstruction cost at most `3 exp(-λ) M ℓ`. -/
theorem natFrameworkScale_recovery_exponential {a q : ℕ}
    (d : MStarDataDiv a) (padding bottom : ℝ) (hpadding : 0 ≤ padding)
    {A : Matrix (Fin q) (Fin q) ℤ} {β B ρ : ℝ} (hA : IsPisotMatrix A β)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hforward : 4 ≤ padding*(d.tailExponent*Real.log β))
    (hbackward : 4 ≤ padding*(d.tailExponent*(-Real.log ρ)))
    (v w : Fin q → ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v = β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero ^ j) w‖ ≤ B * ρ ^ j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℕ in atTop,
      let S := multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ Y
      S.reconstructionCost (cubeThetaMeasure q J) (cubeFrameSymbols A J hJ x) ≤
        (S.M : ℝ)*(S.ell : ℝ)*(3*Real.exp (-multiplicativeLambda d padding Y)) := by
  filter_upwards [natFrameworkScale_reconstruction_cost_eq d padding bottom hpadding hA
      v w x hfull κ J hJ,
    recovery_entropy_exponential d padding (u := d.coeff) (fun _ _ => rfl)
      (integerMatrixEquiv A hA.det_ne_zero) hA.1 hB hρ0 hρ1 hforward hbackward
      hv w hdecay J hJ] with Y heq hbound
  dsimp only
  rw [heq]
  exact hbound.1

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.natFrameworkScale_recovery_exponential

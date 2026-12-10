import LambertDigits.Pisot.Transfer.MultiplicativeFrameworkData
import LambertDigits.Pisot.Transfer.MultiplicativeNamesArithmetic
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationTorus
import LambertDigits.Pisot.Transfer.MultiplicativeSourceMixture
import LambertDigits.Pisot.Transfer.ActiveArrayCode
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.EntropyAdapter

/-!
# Actual multiplicative recovery for the measurable frame

The coded model names and the true orbit names are first identified on
exactly the support of the actual coupled mass.  Lossless cube coding and
the exact class mixture then transport the proved common-cut M3 bound.
The displayed full-point identity is the separate, proved M1 adapter.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages.MatrixCore
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem multiplicative_source_nat_mem_of_mass {a : ℕ} (d : MStarData a)
    {η c : ℝ} {Y : ℕ} {s : Fin (frameworkModulus (multiplicativeD Y))}
    (hK : Nonempty (multiplicativeCoupling d η c Y s)) {ω : ℕ}
    (hω : multiplicativeMassNat d η c Y s ω ≠ 0) :
    multiplicativeSourceNat η c Y s ω ∈
      apClass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s.val := by
  by_contra hn
  have hn' : multiplicativeSourceNat η c Y s ω ∉
      residueClassesSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s := by
    rwa [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  let E := {q : ℕ | multiplicativeSourceNat η c Y s q = multiplicativeSourceNat η c Y s ω}
  have hs := (multiplicative_mass_nat_has_sum d η c Y s).summable.indicator E
  have hh := hs.le_tsum ω (fun q _ => Set.indicator_nonneg
    (fun r _ => multiplicative_mass_nat_nonneg d η c Y s r) q)
  have hle : multiplicativeMassNat d η c Y s ω ≤
      imageMass (multiplicativeMassNat d η c Y s) (multiplicativeSourceNat η c Y s)
        (multiplicativeSourceNat η c Y s ω) := by
    simp only [E, Set.indicator_apply, Set.mem_setOf_eq, if_true] at hh
    apply hh.trans_eq
    unfold imageMass
    apply tsum_congr
    intro q
    split_ifs <;> rfl
  rw [multiplicative_source_nat_uniform d η c Y s hK, uniformMass, if_neg hn'] at hle
  exact hω (le_antisymm hle (multiplicative_mass_nat_nonneg d η c Y s ω))

theorem eventually_multiplicative_model_point_eq_cut {a q : ℕ} (d : MStarData a)
    {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD Y)), ∀ ω : ℕ,
      multiplicativeMassNat d η c Y s ω ≠ 0 → ∀ r : multiplicativeDilation Y,
        multiplicativeModelPoint d η c β v kernel Y s
          (multiplicativeWNat d η c Y s ω) (multiplicativeZNat d η c Y s ω) r =
        bilateralTruncatedPoint β d.coeff v kernel
          (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeSourceNat η c Y s ω))
          (multiplicativeEll Y + multiplicativeH η c Y) (multiplicativeH η c Y) := by
  filter_upwards [eventually_multiplicative_model d hη hc,
    eventually_multiplicative_model_vector_at_arithmetic d hη hc β v kernel]
    with Y hK hpoint s ω hω r
  rw [congrFun (multiplicative_model_point_at_source d η c β v kernel Y s ω) r]
  exact hpoint s (multiplicativeSourceNat η c Y s ω)
    (multiplicative_source_nat_mem_of_mass d (hK s) hω) r

theorem multiplicative_framework_true_names_eq_code {a q : ℕ} (d : MStarData a)
    (η c : ℝ) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) (X : ℝ) (θ : CubeTheta q J)
    (z : Fin (frameworkModulus (multiplicativeD ⌊X⌋₊)) × ℕ) :
    (multiplicativeFrameworkScale d η c A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).trueNames
        (multiplicativeFramework d η c hA v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a θ z =
      cubeArrayCode (multiplicativeTrueCubeArray (integerMatrixEquiv A hA.det_ne_zero)
        v w β d.coeff J hJ ⌊X⌋₊ θ (multiplicativeMixedSource η c ⌊X⌋₊ z)) := by
  let T := integerTorusEndomorphism A
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    (T^[LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource η c ⌊X⌋₊ z) + k.val] x)) = _
  apply congrArg cubeSymbolCode
  apply congrArg (cubeLabel J hJ θ.val)
  change _ = torusQuotient ((integerMatrixEquiv A hA.det_ne_zero ^ k.val)
    (bilateralFullPoint β d.coeff v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w)
      (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource η c ⌊X⌋₊ z))))
  rw [← integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero,
    hfull, ← Function.iterate_add_apply, Nat.add_comm]

theorem eventually_multiplicative_framework_reconstructed_names_eq_code {a q : ℕ}
    (d : MStarData a) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : CubeTheta q J,
      ∀ z : Fin (frameworkModulus (multiplicativeD ⌊X⌋₊)) × ℕ,
        multiplicativeMixedMass d η c ⌊X⌋₊ z ≠ 0 →
        (multiplicativeFrameworkScale d η c A β v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).reconstructedNames θ z =
        cubeArrayCode (multiplicativeTruncatedCubeArray (integerMatrixEquiv A hA.det_ne_zero)
          v w β d.coeff η c J hJ ⌊X⌋₊ θ (multiplicativeMixedSource η c ⌊X⌋₊ z)) := by
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
    (eventually_multiplicative_model_point_eq_cut d hη hc β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w))] with X hpoint θ z hz
  have hω : multiplicativeMassNat d η c ⌊X⌋₊ z.1 z.2 ≠ 0 := by
    intro hzero
    apply hz
    change multiplicativeMassNat d η c ⌊X⌋₊ z.1 z.2 /
      (frameworkModulus (multiplicativeD ⌊X⌋₊) : ℝ) = 0
    rw [hzero, zero_div]
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    ((integerTorusEndomorphism A)^[0 + k.val]
      (torusQuotient (multiplicativeModelPoint d η c β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) ⌊X⌋₊ z.1
        (multiplicativeWNat d η c ⌊X⌋₊ z.1 z.2)
        (multiplicativeZNat d η c ⌊X⌋₊ z.1 z.2) r)))) = _
  rw [zero_add, hpoint z.1 z.2 hω r,
    integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero]
  rfl

/-- Exact identification of the literal frame recovery cost with the
finite arithmetic source used by the common-cut estimate. -/
theorem eventually_multiplicative_framework_reconstruction_cost_eq {a q : ℕ}
    (d : MStarData a) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop,
      (multiplicativeFrameworkScale d η c A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).reconstructionCost
          (cubeThetaMeasure q J) (multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a =
      ∫ θ, conditionalEntropyBit (samplesMass (multiplicativeArithmeticSourceSample ⌊X⌋₊))
        (multiplicativeTruncatedCubeArray (integerMatrixEquiv A hA.det_ne_zero)
          v w β d.coeff η c J hJ ⌊X⌋₊ θ)
        (multiplicativeTrueCubeArray (integerMatrixEquiv A hA.det_ne_zero)
          v w β d.coeff J hJ ⌊X⌋₊ θ) ∂cubeThetaMeasure q J := by
  filter_upwards [eventually_multiplicative_framework_reconstructed_names_eq_code
      d hη hc hA v w κ J hJ,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_multiplicative_mixed_source_samples_mass d hη hc)] with X hrec hsource
  apply integral_congr_ae
  filter_upwards [] with θ
  let U := multiplicativeTruncatedCubeArray (integerMatrixEquiv A hA.det_ne_zero)
    v w β d.coeff η c J hJ ⌊X⌋₊ θ
  let V := multiplicativeTrueCubeArray (integerMatrixEquiv A hA.det_ne_zero)
    v w β d.coeff J hJ ⌊X⌋₊ θ
  let source := multiplicativeMixedSource η c ⌊X⌋₊
  let p := multiplicativeMixedMass d η c ⌊X⌋₊
  have he : conditionalEntropyBit p
      ((multiplicativeFrameworkScale d η c A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).reconstructedNames θ)
      ((multiplicativeFrameworkScale d η c A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).trueNames
          (multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a θ) =
      conditionalEntropyBit p (fun z => cubeArrayCode (U (source z)))
        (fun z => cubeArrayCode (V (source z))) := by
    apply LambertDigits.Examples.Poisson.conditional_entropy_bit_congr_support
    · exact hrec θ
    · intro z hz
      exact multiplicative_framework_true_names_eq_code d η c hA v w x hfull κ J hJ X θ z
  change conditionalEntropyBit p _ _ = _
  rw [he, conditional_entropy_bit_cube_array_code
    (multiplicative_mixed_mass_nonneg d η c ⌊X⌋₊) (multiplicative_mixed_mass_has_sum d η c ⌊X⌋₊)]
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d η c ⌊X⌋₊).summable
    source (multiplicativeArithmeticSourceSample ⌊X⌋₊) hsource U V

theorem eventually_multiplicative_framework_reconstruction_cost_bounds {a q : ℕ}
    (d : MStarData a) {η c C B ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (v w : Fin q → ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v = β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero ^ j) w‖ ≤ B * ρ ^ j)
    (hprefix : ∀ X : ℕ, 0 < X →
      (∑ n ∈ Ioc 0 X, |(d.coeff n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop,
      0 ≤ (multiplicativeFrameworkScale d η c A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).reconstructionCost
          (cubeThetaMeasure q J) (multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a ∧
      (multiplicativeFrameworkScale d η c A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) κ J hJ X).reconstructionCost
          (cubeThetaMeasure q J) (multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a ≤
        ((dilations (multiplicativeD ⌊X⌋₊)).card : ℝ) * (multiplicativeEll ⌊X⌋₊ : ℝ) *
          multiplicativeRecoveryRate v β η C B ρ c J ⌊X⌋₊ := by
  have hu : IsMStar a d.coeff := ⟨d, fun _ _ => rfl⟩
  filter_upwards [eventually_multiplicative_framework_reconstruction_cost_eq
      d hη hc hA v w x hfull κ J hJ,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_multiplicativeCube_M3 (integerMatrixEquiv A hA.det_ne_zero) w
        hA.1 hη hη1 hC hB hρ0 hρ1 hc hcβ hcρ hv d.coeff
        (hasSum_betaSeries_mstar hA.1 hu) hprefix hdecay J hJ)] with X heq hbound
  rw [heq]
  refine ⟨integral_nonneg (fun θ => ?_), hbound.1⟩
  exact LambertDigits.Examples.Poisson.sample_conditional_entropy_nonneg (multiplicativeArithmeticSourceSample ⌊X⌋₊) _ _

/-- The actual frame's recovery cost divided by M·ell tends to zero.
The M1 equality, eigenvector equation and stable decay are supplied by
the separately proved spectral matrix module. -/
theorem multiplicative_framework_reconstruct {a q : ℕ}
    (d : MStarData a) {η c C B ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (v w : Fin q → ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v = β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero ^ j) w‖ ≤ B * ρ ^ j)
    (hprefix : ∀ X : ℕ, 0 < X →
      (∑ n ∈ Ioc 0 X, |(d.coeff n : ℝ)| ^ η) ≤ C * X * (1 + Real.log X))
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (κ : ℝ) (J : ℕ) (hJ : 0 < J) :
    Tendsto (fun X =>
      ((multiplicativeFramework d η c hA v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).scale X).reconstructionCost
          (cubeThetaMeasure q J) (multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).a /
        ((((multiplicativeFramework d η c hA v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).scale X).M : ℝ) *
          ((multiplicativeFramework d η c hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x κ J hJ).scale X).ell))
      atTop (𝓝 0) := by
  have hlimits := eventually_multiplicative_framework_reconstruction_cost_bounds
    d hη hη1 hc hC hB hρ0 hρ1 hA hcβ hcρ v w hv hdecay hprefix x hfull κ J hJ
  apply squeeze_zero' ?_ ?_ ((multiplicativeRecoveryRate_tendsto_zero
    (C := C) (B := B) v hA.1 hη hρ0 hρ1 hc hcβ hcρ J).comp tendsto_nat_floor_atTop)
  · filter_upwards [hlimits] with X hX
    exact div_nonneg hX.1 (by positivity)
  · filter_upwards [hlimits,
      (tendsto_nat_floor_atTop (α := ℝ)).eventually
        (multiplicative_d_tendsto.eventually_gt_atTop 0),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually
        (multiplicative_ell_tendsto.eventually_gt_atTop 0)] with X hX hD hell
    have hM : 0 < (dilations (multiplicativeD ⌊X⌋₊)).card := by
      apply card_pos.mpr
      refine ⟨multiplicativeD ⌊X⌋₊, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩
      exact Nat.div_lt_self hD (by decide : 1 < (2 : ℕ))
    have hMr : (0 : ℝ) < (dilations (multiplicativeD ⌊X⌋₊)).card := by exact_mod_cast hM
    have hellr : (0 : ℝ) < multiplicativeEll ⌊X⌋₊ := by exact_mod_cast hell
    have hden : (0 : ℝ) <
        (dilations (multiplicativeD ⌊X⌋₊)).card * (multiplicativeEll ⌊X⌋₊ : ℝ) :=
      mul_pos hMr hellr
    change _ / (((dilations (multiplicativeD ⌊X⌋₊)).card : ℝ) *
      (multiplicativeEll ⌊X⌋₊ : ℝ)) ≤ _
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm]
    exact hX.2

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_model_point_eq_cut
#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_framework_reconstruction_cost_eq

#print axioms LambertDigits.Pisot.Transfer.multiplicative_framework_reconstruct

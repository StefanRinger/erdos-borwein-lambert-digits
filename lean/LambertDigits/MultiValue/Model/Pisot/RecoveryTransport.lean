import LambertDigits.MultiValue.Model.Pisot.FrameData
import LambertDigits.MultiValue.Model.Pisot.NamesArithmetic
import LambertDigits.MultiValue.Model.Pisot.SourceMixture
import LambertDigits.MultiValue.Model.Pisot.RecoveryRescale
import LambertDigits.Pisot.Transfer.ActiveArrayCode
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.EntropyAdapter

/-! Actual model names, common arithmetic source, and literal recovery cost. -/
noncomputable section
open Finset Filter MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages.MatrixCore
open scoped Classical BigOperators Topology
namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence (pisotTrueCubeArray pisotTruncatedCubeArray)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Exact recovery transport on the actual coupled arithmetic source.
-/
theorem multiplicative_source_nat_mem_of_mass {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {Y : ℕ} {s : Fin (frameworkModulus (multiplicativeD d Y))}
    (hK : Nonempty (multiplicativeCoupling d Y s)) {ω : ℕ}
    (hω : multiplicativeMassNat d Y s ω ≠ 0) :
    multiplicativeSourceNat d Y s ω ∈
      apClass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s.val := by
  by_contra hn
  have hn' : multiplicativeSourceNat d Y s ω ∉
      residueClassesSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s := by
    rwa [← LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample, ModelComparison.probe_eq_apClass]
  let E := {q : ℕ | multiplicativeSourceNat d Y s q = multiplicativeSourceNat d Y s ω}
  have hs := (multiplicative_mass_nat_has_sum d Y s).summable.indicator E
  have hh := hs.le_tsum ω (fun q _ => Set.indicator_nonneg
    (fun r _ => multiplicative_mass_nat_nonneg d Y s r) q)
  have hle : multiplicativeMassNat d Y s ω ≤
      imageMass (multiplicativeMassNat d Y s) (multiplicativeSourceNat d Y s)
        (multiplicativeSourceNat d Y s ω) := by
    simp only [E, Set.indicator_apply, Set.mem_setOf_eq, if_true] at hh
    apply hh.trans_eq
    unfold imageMass
    apply tsum_congr
    intro q
    split_ifs <;> rfl
  rw [multiplicative_source_nat_uniform d Y s hK, uniformMass, if_neg hn'] at hle
  exact hω (le_antisymm hle (multiplicative_mass_nat_nonneg d Y s ω))

/-- Exact recovery transport on the actual coupled arithmetic source.
-/
theorem eventually_multiplicative_model_point_eq_cut {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (β : ℝ)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d Y)), ∀ ω : ℕ,
      multiplicativeMassNat d Y s ω ≠ 0 → ∀ r : multiplicativeDilation d Y,
        multiplicativeModelPoint d β v kernel Y s
          (multiplicativeWNat d Y s ω) (multiplicativeZNat d Y s ω) r =
        bilateralTruncatedPoint β d.coeff v kernel
          (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeSourceNat d Y s ω))
          (multiplicativeEll d Y + multiplicativeH d Y) (multiplicativeH d Y) := by
  filter_upwards [eventually_multiplicative_model d,
    eventually_multiplicative_model_vector_at_arithmetic d β v kernel]
    with Y hK hpoint s ω hω r
  rw [congrFun (multiplicative_model_point_at_source d β v kernel Y s ω) r]
  exact hpoint s (multiplicativeSourceNat d Y s ω)
    (multiplicative_source_nat_mem_of_mass d (hK s) hω) r

/-- Exact recovery transport on the actual coupled arithmetic source.
-/
theorem multiplicative_framework_true_names_eq_code {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) (X : ℝ) (θ : CubeTheta q J)
    (z : Fin (frameworkModulus (multiplicativeD d ⌊X⌋₊)) × ℕ) :
    (multiplicativeFrameworkScale d A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).trueNames
        (multiplicativeFramework d hA v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x theta P J hJ).a θ z =
      cubeArrayCode (pisotTrueCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w J hJ ⌊X⌋₊ θ (multiplicativeMixedSource d ⌊X⌋₊ z)) := by
  let T := integerTorusEndomorphism A
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    (T^[LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource d ⌊X⌋₊ z) + k.val] x)) = _
  apply congrArg cubeSymbolCode
  apply congrArg (cubeLabel J hJ θ.val)
  change _ = torusQuotient ((integerMatrixEquiv A hA.det_ne_zero ^ k.val)
    (bilateralFullPoint β d.coeff v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w)
      (LambertDigits.Arithmetic.Model.coverIndex r.val (multiplicativeMixedSource d ⌊X⌋₊ z))))
  rw [← integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero,
    hfull, ← Function.iterate_add_apply, Nat.add_comm]

/-- Exact recovery transport on the actual coupled arithmetic source.
-/
theorem eventually_multiplicative_framework_reconstructed_names_eq_code {rank q : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) 
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : CubeTheta q J,
      ∀ z : Fin (frameworkModulus (multiplicativeD d ⌊X⌋₊)) × ℕ,
        multiplicativeMixedMass d ⌊X⌋₊ z ≠ 0 →
        (multiplicativeFrameworkScale d A β v
          (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).reconstructedNames θ z =
        cubeArrayCode (pisotTruncatedCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w (Real.log 2) J hJ ⌊X⌋₊ θ (multiplicativeMixedSource d ⌊X⌋₊ z)) := by
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
    (eventually_multiplicative_model_point_eq_cut d β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w))] with X hpoint θ z hz
  have hω : multiplicativeMassNat d ⌊X⌋₊ z.1 z.2 ≠ 0 := by
    intro hzero
    apply hz
    change multiplicativeMassNat d ⌊X⌋₊ z.1 z.2 /
      (frameworkModulus (multiplicativeD d ⌊X⌋₊) : ℝ) = 0
    rw [hzero, zero_div]
  funext r k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    ((integerTorusEndomorphism A)^[0 + k.val]
      (torusQuotient (multiplicativeModelPoint d β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) ⌊X⌋₊ z.1
        (multiplicativeWNat d ⌊X⌋₊ z.1 z.2)
        (multiplicativeZNat d ⌊X⌋₊ z.1 z.2) r)))) = _
  rw [zero_add, hpoint z.1 z.2 hω r,
    integerTorusEndomorphism_iterate_torusQuotient A hA.det_ne_zero]
  rfl

/-- Exact recovery transport on the actual coupled arithmetic source.
-/
theorem eventually_multiplicative_framework_reconstruction_cost_eq {rank q : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) 
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v w : Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ X : ℝ in atTop,
      (multiplicativeFrameworkScale d A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).reconstructionCost
          (cubeThetaMeasure q J) (multiplicativeFramework d hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x theta P J hJ).a =
      ∫ θ, conditionalEntropyBit (samplesMass (d.majorantModel.pisotArithmeticSourceSample ⌊X⌋₊))
        (pisotTruncatedCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w (Real.log 2) J hJ ⌊X⌋₊ θ)
        (pisotTrueCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w J hJ ⌊X⌋₊ θ) ∂cubeThetaMeasure q J := by
  filter_upwards [eventually_multiplicative_framework_reconstructed_names_eq_code
      d hA v w theta P J hJ,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually
      (eventually_multiplicative_mixed_source_samples_mass d)] with X hrec hsource
  apply integral_congr_ae
  filter_upwards [] with θ
  let U := pisotTruncatedCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w (Real.log 2) J hJ ⌊X⌋₊ θ
  let V := pisotTrueCubeArray d.majorantModel (integerMatrixEquiv A hA.det_ne_zero) β d.coeff v w J hJ ⌊X⌋₊ θ
  let source := multiplicativeMixedSource d ⌊X⌋₊
  let p := multiplicativeMixedMass d ⌊X⌋₊
  have he : conditionalEntropyBit p
      ((multiplicativeFrameworkScale d A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).reconstructedNames θ)
      ((multiplicativeFrameworkScale d A β v
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).trueNames
          (multiplicativeFramework d hA v
            (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x theta P J hJ).a θ) =
      conditionalEntropyBit p (fun z => cubeArrayCode (U (source z)))
        (fun z => cubeArrayCode (V (source z))) := by
    apply LambertDigits.Examples.Poisson.conditional_entropy_bit_congr_support
    · exact hrec θ
    · intro z hz
      exact multiplicative_framework_true_names_eq_code d hA v w x hfull theta P J hJ X θ z
  change conditionalEntropyBit p _ _ = _
  rw [he, conditional_entropy_bit_cube_array_code
    (multiplicative_mixed_mass_nonneg d ⌊X⌋₊) (multiplicative_mixed_mass_has_sum d ⌊X⌋₊)]
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d ⌊X⌋₊).summable
    source (d.majorantModel.pisotArithmeticSourceSample ⌊X⌋₊) hsource U V

/-- The actual normalized reconstruction
    cost tends to zero on every real scale, for the exact auxiliary datum
    whose common cut is the paper's spectral cut.
-/
theorem multiplicative_framework_reconstruct_rescaled {rank q : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) {B ρ c : ℝ}
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hc2 : c ≤ Real.log 2)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ)
    (v w : Fin q → ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v = β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero ^ j) w‖ ≤ B * ρ ^ j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank) (J : ℕ) (hJ : 0 < J) :
    let e := d.withGrowthPower (Real.log 2/c) (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)
    let F := multiplicativeFramework e hA v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x theta P J hJ
    Tendsto (fun X : ℝ => (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a /
      (((F.scale X).M : ℝ) * (F.scale X).ell)) atTop (𝓝 0) := by
  dsimp only
  let e := d.withGrowthPower (Real.log 2/c) (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)
  let F := multiplicativeFramework e hA v
    (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) x theta P J hJ
  change Tendsto (fun X : ℝ => (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a /
    (((F.scale X).M : ℝ) * (F.scale X).ell)) atTop (𝓝 0)
  obtain ⟨rate, hrate, hbound⟩ := exists_pisotCubeRecovery_rescaled d
    (u := d.coeff) (fun _ _ => rfl) (integerMatrixEquiv A hA.det_ne_zero)
    hA.1 hB hρ0 hρ1 hc hcβ hcρ hc2 hv w hdecay J hJ
  have heq := eventually_multiplicative_framework_reconstruction_cost_eq
    e hA v w x hfull theta P J hJ
  have hlimits : ∀ᶠ X : ℝ in atTop,
      0 ≤ (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a ∧
      (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a ≤
        ((dilations (multiplicativeD e ⌊X⌋₊)).card : ℝ) *
          (multiplicativeEll e ⌊X⌋₊ : ℝ) * rate ⌊X⌋₊ := by
    filter_upwards [heq, (tendsto_nat_floor_atTop (α := ℝ)).eventually hbound]
      with X hX hM
    change 0 ≤ (multiplicativeFrameworkScale e A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w) theta P J hJ X).reconstructionCost
      (cubeThetaMeasure q J) F.a ∧ _
    have heq' : (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a =
        ∫ θ, conditionalEntropyBit (samplesMass (e.majorantModel.pisotArithmeticSourceSample ⌊X⌋₊))
          (pisotTruncatedCubeArray e.majorantModel (integerMatrixEquiv A hA.det_ne_zero)
            β d.coeff v w (Real.log 2) J hJ ⌊X⌋₊ θ)
          (pisotTrueCubeArray e.majorantModel (integerMatrixEquiv A hA.det_ne_zero)
            β d.coeff v w J hJ ⌊X⌋₊ θ) ∂cubeThetaMeasure q J := hX
    change 0 ≤ (F.scale X).reconstructionCost (cubeThetaMeasure q J) F.a ∧ _
    rw [heq']
    refine ⟨integral_nonneg (fun θ => ?_), hM.1⟩
    exact LambertDigits.Examples.Poisson.sample_conditional_entropy_nonneg (e.majorantModel.pisotArithmeticSourceSample ⌊X⌋₊) _ _
  apply squeeze_zero' ?_ ?_ (hrate.comp (tendsto_nat_floor_atTop (α := ℝ)))
  · filter_upwards [hlimits] with X hX
    exact div_nonneg hX.1 (by positivity)
  · filter_upwards [hlimits,
      (tendsto_nat_floor_atTop (α := ℝ)).eventually
        ((LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_tendsto e.majorantModel).eventually_gt_atTop 0),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually
        ((LambertDigits.Normality.Divergence.Exponential.ActiveParameters.ell_tendsto e.majorantModel).eventually_gt_atTop 0)]
      with X hX hD hell
    have hM : 0 < (dilations (multiplicativeD e ⌊X⌋₊)).card := by
      apply card_pos.mpr
      refine ⟨multiplicativeD e ⌊X⌋₊, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩
      exact Nat.div_lt_self hD (by decide : 1 < (2 : ℕ))
    have hMr : (0 : ℝ) < (dilations (multiplicativeD e ⌊X⌋₊)).card := by exact_mod_cast hM
    have hellr : (0 : ℝ) < multiplicativeEll e ⌊X⌋₊ := by exact_mod_cast hell
    have hden := mul_pos hMr hellr
    change _ / (((dilations (multiplicativeD e ⌊X⌋₊)).card : ℝ) *
      (multiplicativeEll e ⌊X⌋₊ : ℝ)) ≤ _
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm]
    exact hX.2

#print axioms multiplicative_framework_reconstruct_rescaled

#print axioms eventually_multiplicative_framework_reconstruction_cost_eq
end LambertDigits.MultiValue.Model.Pisot

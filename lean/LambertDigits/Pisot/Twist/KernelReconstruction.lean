import LambertDigits.Pisot.Twist.KernelFrameworkData
import LambertDigits.Pisot.Twist.KernelTruncation
import LambertDigits.Pisot.Transfer.BilateralReadSum
import LambertDigits.Pisot.Transfer.ActiveSourceMixture
import LambertDigits.Pisot.Transfer.ActiveArrayCode
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.EntropyAdapter

/-! # Reconstruction of the actual twist framework on the same source -/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

theorem eventually_twist_model_point_eq_cut {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    {f : ℕ → ℤ} {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (hdiv : ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (activeD f Y)), ∀ ω : ℕ,
      activeMassNat f C c hbound Y s ω ≠ 0 →
      ∀ d : ↥(dilations (activeD f Y)),
        twistModelPoint hβ χ k₀ hk f C c Y s (twistWNat k₀ hk f C c Y s ω)
          (activeZNat f C c hbound Y s ω) d =
        bilateralTruncatedPoint β (fun n => χ (n : ℤ) *
          LambertDigits.Averages.stronglyAdditiveCompanion f n)
          (powerVector (pisotDegree β) β) (pisotStableSums hβ)
          (LambertDigits.Arithmetic.Model.coverIndex d.val (activeSourceNat f C c Y s ω))
          (activeEll f Y + activeH f c Y) (activeH f c Y) := by
  filter_upwards [eventually_active_model hc hbound hdiv,
    eventually_twist_model_point_at_arithmetic hβ hk hχ hc hbound hdiv,
    eventually_commonCut_rectangular hc hdiv] with Y hK hpoint hrect
  intro s ω hω d
  have hn := active_source_nat_mem_of_mass (hK s) hω
  have hnS : activeSourceNat f C c Y s ω ∈ LambertDigits.Arithmetic.Model.sample (activeN f Y) := by
    rw [LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample] at hn
    exact (mem_filter.mp hn).1
  have hH := hrect d.val d.property (activeSourceNat f C c Y s ω) hnS
  have hp := hpoint s (activeSourceNat f C c Y s ω) hn d
  simp only [twistWNat, activeRemainderSource, if_pos hn, activeZNat]
  rw [hp, active_bilateralTruncatedPoint_eq_signedRead β
    (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n) f _ _ c Y hH]
  rfl

theorem twist_framework_true_names_eq_code {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ)
    (k₀ : ℕ) (hk : 0 < k₀) (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (J : ℕ) (hJ : 0 < J) (Y : ℝ) (θ : CubeTheta (pisotDegree β) J)
    (x : Fin (frameworkModulus (activeD f Y)) × ℕ) :
    (twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).trueNames
      (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a θ x =
      cubeArrayCode (twistTrueCubeArray hβ χ f J hJ Y θ (activeMixedSource f C c Y x)) := by
  let T : UnitAddTorus (Fin (pisotDegree β)) → UnitAddTorus (Fin (pisotDegree β)) :=
    integerTorusEndomorphism (q := pisotDegree β) (companionMatrix (minpoly ℤ β))
  funext d k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    (T^[LambertDigits.Arithmetic.Model.coverIndex d.val (activeMixedSource f C c Y x) + k.val]
      (powerPoint β (betaSeries β (fun n => χ (n : ℤ) *
        LambertDigits.Averages.stronglyAdditiveCompanion f n))))) = _
  apply congrArg cubeSymbolCode
  apply congrArg (cubeLabel J hJ θ.val)
  have ho := congrFun (matrixOrbit_powerPoint hβ.2.1
    (betaSeries β (fun n => χ (n : ℤ) * LambertDigits.Averages.stronglyAdditiveCompanion f n)))
    (LambertDigits.Arithmetic.Model.coverIndex d.val (activeMixedSource f C c Y x))
  change T^[_] (powerPoint β _) = _ at ho
  change _ = T^[k.val]
    (torusPowerOrbit β (betaSeries β (fun n => χ (n : ℤ) *
      LambertDigits.Averages.stronglyAdditiveCompanion f n))
      (pisotDegree β) (LambertDigits.Arithmetic.Model.coverIndex d.val (activeMixedSource f C c Y x)))
  rw [← ho, ← Function.iterate_add_apply, Nat.add_comm]

theorem eventually_twist_framework_reconstructed_names_eq_code {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ : CubeTheta (pisotDegree β) J,
      ∀ x : Fin (frameworkModulus (activeD f Y)) × ℕ,
        activeMixedMass f C c hbound Y x ≠ 0 →
        (twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).reconstructedNames θ x =
          cubeArrayCode (twistTruncatedCubeArray hβ χ f c J hJ Y θ
            (activeMixedSource f C c Y x)) := by
  filter_upwards [eventually_twist_model_point_eq_cut hβ hk hχ hc hbound hdiv] with Y hpoint
  intro θ x hx
  have hω : activeMassNat f C c hbound Y x.1 x.2 ≠ 0 := by
    intro hz
    apply hx
    change activeMassNat f C c hbound Y x.1 x.2 / (frameworkModulus (activeD f Y) : ℝ) = 0
    rw [hz, zero_div]
  funext d k
  change cubeSymbolCode (cubeLabel J hJ θ.val
    ((integerTorusEndomorphism (companionMatrix (minpoly ℤ β)))^[0 + k.val]
      (torusQuotient (twistModelPoint hβ χ k₀ hk f C c Y x.1
        (twistWNat k₀ hk f C c Y x.1 x.2) (activeZNat f C c hbound Y x.1 x.2) d)))) = _
  rw [zero_add, hpoint x.1 x.2 hω d,
    integerTorusEndomorphism_iterate_torusQuotient _ (pisot_companionMatrix_det_ne_zero hβ)]
  rfl

theorem eventually_twist_framework_reconstruction_cost_eq {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℝ in atTop,
      (twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).reconstructionCost
        (cubeThetaMeasure (pisotDegree β) J) (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a =
      ∫ θ, conditionalEntropyBit (samplesMass (activeArithmeticSourceSample f Y))
        (twistTruncatedCubeArray hβ χ f c J hJ Y θ) (twistTrueCubeArray hβ χ f J hJ Y θ)
        ∂cubeThetaMeasure (pisotDegree β) J := by
  filter_upwards [eventually_twist_framework_reconstructed_names_eq_code hβ hk hχ hC hc
    hbound hdiv J hJ, eventually_active_mixed_source_samples_mass hc hbound hdiv]
    with Y hrec hsource
  apply integral_congr_ae
  filter_upwards [] with θ
  let U := twistTruncatedCubeArray hβ χ f c J hJ Y θ
  let V := twistTrueCubeArray hβ χ f J hJ Y θ
  let source := activeMixedSource f C c Y
  let p := activeMixedMass f C c hbound Y
  have he : conditionalEntropyBit p
      ((twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).reconstructedNames θ)
      ((twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).trueNames
        (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a θ) =
      conditionalEntropyBit p (fun x => cubeArrayCode (U (source x)))
        (fun x => cubeArrayCode (V (source x))) := by
    apply LambertDigits.Examples.Poisson.conditional_entropy_bit_congr_support
    · exact hrec θ
    · intro x hx
      exact twist_framework_true_names_eq_code hβ χ k₀ hk f C hC c hbound J hJ Y θ x
  change conditionalEntropyBit p _ _ = _
  rw [he, conditional_entropy_bit_cube_array_code (active_mixed_mass_nonneg f C c hbound Y)
    (active_mixed_mass_has_sum f C c hbound Y)]
  exact conditional_entropy_bit_source_law (active_mixed_mass_has_sum f C c hbound Y).summable
    source (activeArithmeticSourceSample f Y) hsource U V

theorem eventually_twist_framework_reconstruction_cost_bounds {β C B ρ c : ℝ}
    (hβ : IsPisot β) {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) {f : ℕ → ℤ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (hdiv : ActivePrimeDivergence f)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcβ : c ≤ Real.log β)
    (hcρ : c ≤ -Real.log ρ) (hdecay : ∀ j, ‖pisotStableSums hβ j‖ ≤ B * ρ ^ j)
    (J : ℕ) (hJ : 0 < J) :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ (twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).reconstructionCost
        (cubeThetaMeasure (pisotDegree β) J) (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a ∧
      (twistFrameworkScale hβ χ k₀ hk f C hC c hbound J hJ Y).reconstructionCost
        (cubeThetaMeasure (pisotDegree β) J) (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a ≤
      ((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ) *
        activeRecoveryRate f β ((periodicIntegerMax k₀ χ : ℝ) * C) B ρ c J Y := by
  filter_upwards [eventually_twist_framework_reconstruction_cost_eq hβ hk hχ hC hc hbound hdiv J hJ,
    eventually_twistCube_M3 hβ χ (Nat.cast_nonneg (periodicIntegerMax k₀ χ))
      (periodicIntegerMax_real_bound hk hχ) (by linarith : 0 ≤ C) hbound hdiv hB
      hρ0 hρ1 hc hcβ hcρ hdecay J hJ] with Y heq hboundY
  rw [heq]
  refine ⟨integral_nonneg (fun θ => ?_), hboundY.1⟩
  exact LambertDigits.Examples.Poisson.sample_conditional_entropy_nonneg (activeArithmeticSourceSample f Y) _ _

theorem twist_framework_reconstruct {β C B ρ c : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    {f : ℕ → ℤ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (hdiv : ActivePrimeDivergence f)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcβ : c ≤ Real.log β)
    (hcρ : c ≤ -Real.log ρ) (hdecay : ∀ j, ‖pisotStableSums hβ j‖ ≤ B * ρ ^ j)
    (J : ℕ) (hJ : 0 < J) :
    Tendsto (fun Y =>
      ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).reconstructionCost
        (cubeThetaMeasure (pisotDegree β) J) (twistFramework hβ χ k₀ hk f C hC c hbound J hJ).a /
        (((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).M *
          ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).ell : ℝ))
      atTop (𝓝 0) := by
  have hlimits := eventually_twist_framework_reconstruction_cost_bounds
    hβ hk hχ hC hc hbound hdiv hB hρ0 hρ1 hcβ hcρ hdecay J hJ
  apply squeeze_zero' ?_ ?_ (activeRecoveryRate_tendsto_zero
    (C := (periodicIntegerMax k₀ χ : ℝ) * C) (B := B)
    hdiv hβ.1 hρ0 hρ1 hc hcβ hcρ J)
  · filter_upwards [hlimits] with Y hY
    exact div_nonneg hY.1 (by positivity)
  · filter_upwards [hlimits, (active_ell_tendsto hdiv).eventually_gt_atTop 0] with Y hY hell
    have hM : 0 < (dilations (activeD f Y)).card := by
      apply card_pos.mpr
      refine ⟨activeD f Y, mem_Ioc.mpr ⟨?_, le_rfl⟩⟩
      exact Nat.div_lt_self (active_d_pos f Y) (by decide : 1 < (2 : ℕ))
    have hMr : (0 : ℝ) < (dilations (activeD f Y)).card := by exact_mod_cast hM
    have hellr : (0 : ℝ) < activeEll f Y := by exact_mod_cast hell
    have hden : (0 : ℝ) < (dilations (activeD f Y)).card * (activeEll f Y : ℝ) :=
      mul_pos hMr hellr
    change _ / (((dilations (activeD f Y)).card : ℝ) * (activeEll f Y : ℝ)) ≤ _
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm]
    exact hY.2

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.eventually_twist_model_point_eq_cut
#print axioms LambertDigits.Pisot.Twist.eventually_twist_framework_reconstruction_cost_eq
#print axioms LambertDigits.Pisot.Twist.twist_framework_reconstruct

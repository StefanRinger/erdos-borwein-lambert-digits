import LambertDigits.Pisot.Twist.KernelFrameworkData
import LambertDigits.Pisot.Twist.KernelAtoms
import LambertDigits.Pisot.Twist.KernelTowerNumerics
import LambertDigits.Pisot.Transfer.ActiveAtomCap

/-! # The twisted atom cap on the original natural-number source -/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Sieve.PrimeClasses LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false

theorem eventually_twist_reference_atom {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ z : ℤ, Int.gcd z (k₀ : ℤ) = 1 → χ z ≠ 0)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) /
      (J : ℝ) < 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ : CubeTheta (pisotDegree β) J,
      ∀ s : Fin (frameworkModulus (activeD f Y)), ∀ w : ℕ,
      ∀ words : ↥(dilations (activeD f Y)) → Fin (activeEll f Y) → Fin (pisotDegree β) → Fin J,
      ∀ e : ActiveColorRecord f C hC c Y,
      (∑' z : activeColorField f C c Y,
        if colorAffineCubeWords (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ θ.val
            (activeEll f Y) (twistTranslation hβ χ k₀ hk f c Y s w)
            (twistPisotReadMatrix hβ χ k₀ f c Y s ((twistRestCode k₀ hk f c Y).decode w).1)
            (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) z = words ∧
          activeColorRecord f C hC c β Y s z = e then (activeReference f C c hbound Y).mass z else 0) ≤
      (∑' z : activeColorField f C c Y,
        if activeColorRecord f C hC c β Y s z = e then (activeReference f C c hbound Y).mass z else 0) *
          (2 : ℝ) ^ (-poissonRecordGain (activeModelMass f C hC Y) e.2) := by
  have hv0 : powerVector (pisotDegree β) β ≠ 0 :=
    powerVector_ne_zero (pisotDegree_pos_of_isIntegral hβ.2.1) β
  have hv : realMatrixMap (q := pisotDegree β) (companionMatrix (minpoly ℤ β))
      (powerVector (pisotDegree β) β) = β • powerVector (pisotDegree β) β :=
    companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1) β (minpoly.aeval ℤ β)
  obtain ⟨CT, gap, hCT, hgap, hcap⟩ := weighted_poisson_color_affine_cube_atom
    (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) β hβ.1
    (powerVector (pisotDegree β) β) hv0 hv J hJ hgrid
  let K : ℝ := C * (periodicIntegerMax k₀ χ : ℝ)
  have hK : 0 ≤ K := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_ge_atTop 1,
    (active_poisson_nu_tendsto hC hbound hdiv).eventually_ge_atTop 2,
    (active_l0_tendsto hdiv).eventually_gt_atTop 0,
    (active_ell_tendsto hdiv).eventually_ge_atTop 1,
    eventually_active_boundaries_fit hβ.1 hC hbound hdiv,
    eventually_twist_tower_numerics hβ.1 hC hbound hdiv K hCT hgap,
    (active_d_tendsto hdiv).eventually_ge_atTop k₀]
      with Y hmu hnu hL hell hfit hnum hkD θ s w words e
  let μ : ↥(primeValueAlphabet C) → ℝ := fun b =>
    colorMean (activeModelPrimes f Y) (activePrimeColor f C hbound Y) b
  have hμ : ∀ b, 0 ≤ μ b := fun b => color_mean_nonneg _ _ _
  have hm : μ (activePivotColor f C hC Y) = activeModelMass f C hC Y :=
    active_pivot_color_mean_eq f C hC hbound Y
  have hb := active_pivot_value_spec f C hC Y
  let r := ((twistRestCode k₀ hk f c Y).decode w).1
  let weights : ↥(dilations (activeD f Y)) → ℕ → ℝ :=
    fun d j => twistReadWeight χ k₀ f Y s r d (j : ℤ)
  have hlow : ∀ d j, (d, j) ∈ activeCandidates f C hC β Y s →
      1 ≤ |((activePivotColor f C hC Y).val : ℝ) * weights d j| := by
    intro d j hj
    have hp := twist_read_weight_candidate_bounds hk hχ hunit hkD r d j hj
    have hb1 : 1 ≤ |((activePivotColor f C hC Y).val : ℝ)| :=
      integer_real_abs_ge_one hb.1
    rw [abs_mul]
    dsimp only [weights]
    nlinarith [abs_nonneg (twistReadWeight χ k₀ f Y s r d (j : ℤ))]
  have hhigh : ∀ d j, (d, j) ∈ activeCandidates f C hC β Y s →
      |((activePivotColor f C hC Y).val : ℝ) * weights d j| ≤ K := by
    intro d j hj
    have hp := twist_read_weight_candidate_bounds hk hχ hunit hkD r d j hj
    rw [abs_mul]
    exact mul_le_mul hb.2 hp.2 (abs_nonneg _) (by linarith)
  rcases e with ⟨rout, e⟩
  have hh := hcap ↥(activeShifts f c Y) ↥(primeValueAlphabet C) ↥(dilations (activeD f Y))
    μ hμ (activePivotColor f C hC Y) (activePoissonNu f C hC Y)
    (by rwa [hm]) hnu (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) weights K hK
    (activeCandidates f C hC β Y s) (activeCandidatesOffset f c Y s)
    (active_candidates_offset_inj_on hL hfit) (twistTranslation hβ χ k₀ hk f c Y s w)
    (twistPisotReadMatrix hβ χ k₀ f c Y s r)
    (twist_pisot_read_matrix_at_candidate hβ χ k₀ r hL hfit) hlow hhigh
    (activeK f C hC β Y) (activeK f C hC β Y) (activeK f C hC β Y) (activeEll f Y) hell
    (fun _ _ _ hj ht hjt => active_candidates_distance hL hj ht hjt)
    (fun _ _ hj => active_candidates_positions hL hfit hj)
    (by rw [hm]; exact hnum.1) (by rw [hm]; exact hnum.2) θ.val words rout e
  simpa only [hm, μ, r, colorProductReference, activeReference, weightedEventMass,
    Set.indicator, Set.mem_setOf_eq, activeColorRecord, activeRecordCoordinates] using hh

theorem eventually_twist_reference_nat_atom {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ z : ℤ, Int.gcd z (k₀ : ℤ) = 1 → χ z ≠ 0)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) /
      (J : ℝ) < 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ : CubeTheta (pisotDegree β) J,
      ∀ s : Fin (frameworkModulus (activeD f Y)), ∀ w x e,
      (∑' z : activeColorField f C c Y,
        if twistModelName hβ χ k₀ hk f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z) = x ∧
          activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z) = e
        then (activeReference f C c hbound Y).mass z else 0) ≤
      (∑' z : activeColorField f C c Y,
        if activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z) = e
        then (activeReference f C c hbound Y).mass z else 0) *
          (2 : ℝ) ^ (-activeGainNat f C hC c Y s w e) := by
  filter_upwards [eventually_twist_reference_atom (c := c) hβ hk hχ hunit hC hbound hdiv J hJ hgrid]
    with Y hY θ s w
  let X := colorAffineCubeWords (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ θ.val
    (activeEll f Y) (twistTranslation hβ χ k₀ hk f c Y s w)
    (twistPisotReadMatrix hβ χ k₀ f c Y s ((twistRestCode k₀ hk f c Y).decode w).1)
    (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ))
  let code : (↥(dilations (activeD f Y)) → Fin (activeEll f Y) → Fin (pisotDegree β) → Fin J) →
      (↥(dilations (activeD f Y)) → Fin (activeEll f Y) → ℕ) :=
    fun a => cubeArrayCode (fun dk => a dk.1 dk.2)
  have hcode : Function.Injective code := by
    intro a b hab
    have h := cubeArrayCode_injective hab
    funext d k
    exact congrFun h (d, k)
  have hword := atom_bound_observation_code (activeReference f C c hbound Y).mass
    (activeReference f C c hbound Y).nonneg X (activeColorRecord f C hC c β Y s)
    (fun e => poissonRecordGain (activeModelMass f C hC Y) e.2) code hcode (by
      intro a e
      convert hY θ s w a e using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  have hrecord := LambertDigits.Examples.Poisson.Poisson.atom_bound_recordcode
    (activeReference f C c hbound Y).mass (fun z => code (X z))
    (activeColorRecord f C hC c β Y s)
    (activeRecordCode f C hC c Y).code (activeRecordCode f C hC c Y).decode
    (LambertDigits.Examples.Poisson.sources_code_decode_code (activeRecordCode f C hC c Y))
    (fun e => poissonRecordGain (activeModelMass f C hC Y) e.2) hword
  have hname (z : activeColorField f C c Y) :
      twistModelName hβ χ k₀ hk f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z) = code (X z) := by
    funext d k
    simp only [twistModelName, twistModelPoint, cubeWordCode, code, cubeArrayCode,
      X, colorAffineCubeWords, LambertDigits.Examples.Poisson.sources_code_decode_code]
  have heta (z : activeColorField f C c Y) :
      activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z) =
        (activeRecordCode f C hC c Y).code (activeColorRecord f C hC c β Y s z) := by
    simp only [activeEtaNat, LambertDigits.Examples.Poisson.sources_code_decode_code]
  intro x e
  specialize hrecord x e
  simp_rw [hname, heta]
  dsimp only [activeGainNat]
  convert hrecord using 1 <;> congr <;> funext z <;> split_ifs <;> rfl

theorem twist_framework_atom_bound {β : ℝ} (hβ : IsPisot β)
    {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ z : ℤ, Int.gcd z (k₀ : ℤ) = 1 → χ z ≠ 0)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) /
      (J : ℝ) < 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ s w x e,
      (∑' ω, if ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).modelName θ s w
          (((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).zStar s ω) = x ∧
        ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).eta s w
          (((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).zStar s ω) = e
        then ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).p s ω else 0) ≤
      (∑' ω, if ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).eta s w
          (((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).zStar s ω) = e
        then ((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).p s ω else 0) *
          (2 : ℝ) ^ (-((twistFramework hβ χ k₀ hk f C hC c hbound J hJ).scale Y).gain s w e) := by
  filter_upwards [eventually_twist_reference_nat_atom (c := c) hβ hk hχ hunit hC hbound hdiv J hJ hgrid,
    eventually_active_model hc hbound hdiv] with Y hY hK θ s w
  have hZ : weightedPushforward (activeMassNat f C c hbound Y s)
      (fun ω => ((activeSourcesCode f C c Y).decode ω).2) =
      (activeReference f C c hbound Y).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact active_source_nat_model_marginal f C c hbound Y s (hK s)
  have hcap := LambertDigits.Examples.Poisson.Poisson.atom_bound_source_law (activeMassNat f C c hbound Y s)
    (active_mass_nat_has_sum f C c hbound Y s).summable
    (fun ω => ((activeSourcesCode f C c Y).decode ω).2) (activeReference f C c hbound Y).mass hZ
    (fun z => twistModelName hβ χ k₀ hk f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z))
    (fun z => activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z))
    (activeGainNat f C hC c Y s w) (by
      intro a e
      convert hY θ s w a e using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [twistFramework, twistFrameworkScale, activeZStarNat, activeGainNat]
  dsimp only [activeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.eventually_twist_reference_atom
#print axioms LambertDigits.Pisot.Twist.twist_framework_atom_bound

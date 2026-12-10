import LambertDigits.Pisot.Transfer.AdditiveFrameworkData
import LambertDigits.Pisot.Transfer.AdditiveAffineAtoms
import LambertDigits.Pisot.Transfer.ActiveTowerNumerics
import LambertDigits.Pisot.Transfer.ActiveArrayCode

/-!
# The actual atom cap of the additive Pisot frame

The central tower cap is first applied to the entire colored product field.
Lossless word and record codes, together with the proved joint model
marginal, then transport it to precisely the natural source of the entropy frame.
-/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Sieve.PrimeClasses LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

/-- Injective recoding of the observed word, with the empty off-range cases. -/
theorem atom_bound_observation_code {Ω A B E : Type*}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A) (η : Ω → E) (G : E → ℝ)
    (code : A → B) (hcode : Function.Injective code)
    (hatom : ∀ a e,
      (∑' ω, if X ω = a ∧ η ω = e then p ω else 0) ≤
        (∑' ω, if η ω = e then p ω else 0) * (2 : ℝ) ^ (-G e)) :
    ∀ b e,
      (∑' ω, if code (X ω) = b ∧ η ω = e then p ω else 0) ≤
        (∑' ω, if η ω = e then p ω else 0) * (2 : ℝ) ^ (-G e) := by
  intro b e
  by_cases hb : ∃ a, code a = b
  · obtain ⟨a, rfl⟩ := hb
    simpa only [hcode.eq_iff] using hatom a e
  · have hn (ω : Ω) : code (X ω) ≠ b := fun h => hb ⟨X ω, h⟩
    simp only [hn, false_and, if_false, tsum_zero]
    exact mul_nonneg (tsum_nonneg (fun ω => by split_ifs; exact hp ω; exact le_rfl))
      (Real.rpow_nonneg (by norm_num) _)

/-- The literal reference-field estimate before any natural coding. -/
theorem eventually_active_reference_atom {β : ℝ} (hβ : IsPisot β)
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
            (activeEll f Y) (activeTranslation hβ f c Y s w)
            (activePisotReadMatrix hβ f c Y s) (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) z = words ∧
          activeColorRecord f C hC c β Y s z = e then (activeReference f C c hbound Y).mass z else 0) ≤
      (∑' z : activeColorField f C c Y,
        if activeColorRecord f C hC c β Y s z = e then (activeReference f C c hbound Y).mass z else 0) *
          (2 : ℝ) ^ (-poissonRecordGain (activeModelMass f C hC Y) e.2) := by
  have hv0 : powerVector (pisotDegree β) β ≠ 0 :=
    powerVector_ne_zero (pisotDegree_pos_of_isIntegral hβ.2.1) β
  have hv : realMatrixMap (q := pisotDegree β) (companionMatrix (minpoly ℤ β))
      (powerVector (pisotDegree β) β) = β • powerVector (pisotDegree β) β :=
    companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1) β (minpoly.aeval ℤ β)
  obtain ⟨CT, gap, hCT, hgap, hcap⟩ := poisson_color_affine_cube_atom
    (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) β hβ.1
    (powerVector (pisotDegree β) β) hv0 hv J hJ hgrid
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_ge_atTop 1,
    (active_poisson_nu_tendsto hC hbound hdiv).eventually_ge_atTop 2,
    (active_l0_tendsto hdiv).eventually_gt_atTop 0,
    (active_ell_tendsto hdiv).eventually_ge_atTop 1,
    eventually_active_boundaries_fit hβ.1 hC hbound hdiv,
    eventually_active_tower_numerics hβ.1 hC hbound hdiv hCT hgap]
      with Y hmu hnu hL hell hfit hnum θ s w words e
  let μ : ↥(primeValueAlphabet C) → ℝ := fun b =>
    colorMean (activeModelPrimes f Y) (activePrimeColor f C hbound Y) b
  have hμ : ∀ b, 0 ≤ μ b := fun b => color_mean_nonneg _ _ _
  have hm : μ (activePivotColor f C hC Y) = activeModelMass f C hC Y :=
    active_pivot_color_mean_eq f C hC hbound Y
  have hb := active_pivot_value_spec f C hC Y
  have hbR : ((activePivotColor f C hC Y).val : ℝ) ≠ 0 := by
    exact_mod_cast hb.1
  have hnumY := hnum (activePivotValue f C hC Y) hb.1 hb.2
  rcases e with ⟨r, e⟩
  have hh := hcap ↥(activeShifts f c Y) ↥(primeValueAlphabet C) ↥(dilations (activeD f Y))
    μ hμ (activePivotColor f C hC Y) (activePoissonNu f C hC Y)
    (by rwa [hm]) hnu (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ)) hbR
    (activeCandidates f C hC β Y s) (activeCandidatesOffset f c Y s)
    (active_candidates_offset_inj_on hL hfit) (activeTranslation hβ f c Y s w)
    (activePisotReadMatrix hβ f c Y s) (active_pisot_read_matrix_at_candidate hβ hL hfit)
    (activeK f C hC β Y) (activeK f C hC β Y) (activeK f C hC β Y) (activeEll f Y) hell
    (fun _ _ _ hj ht hjt => active_candidates_distance hL hj ht hjt)
    (fun _ _ hj => active_candidates_positions hL hfit hj)
    (by rw [hm]; exact hnumY.1)
    (by rw [hm]; exact hnumY.2) θ.val words r e
  simpa only [hm, μ, colorProductReference, activeReference, weightedEventMass,
    Set.indicator, Set.mem_setOf_eq, activeColorRecord, activeRecordCoordinates] using hh

/-- Actual field, natural word code, natural record code. -/
theorem eventually_active_reference_nat_atom {β : ℝ} (hβ : IsPisot β)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) /
      (J : ℝ) < 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ : CubeTheta (pisotDegree β) J,
      ∀ s : Fin (frameworkModulus (activeD f Y)), ∀ w x e,
      (∑' z : activeColorField f C c Y,
        if activeModelName hβ f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z) = x ∧
          activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z) = e
        then (activeReference f C c hbound Y).mass z else 0) ≤
      (∑' z : activeColorField f C c Y,
        if activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z) = e
        then (activeReference f C c hbound Y).mass z else 0) *
          (2 : ℝ) ^ (-activeGainNat f C hC c Y s w e) := by
  filter_upwards [eventually_active_reference_atom (c := c) hβ hC hbound hdiv J hJ hgrid]
    with Y hY θ s w
  let X := colorAffineCubeWords (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) J hJ θ.val
    (activeEll f Y) (activeTranslation hβ f c Y s w)
    (activePisotReadMatrix hβ f c Y s) (fun b : ↥(primeValueAlphabet C) => (b.val : ℝ))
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
      activeModelName hβ f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z) = code (X z) := by
    funext d k
    simp only [activeModelName, activeModelPoint, cubeWordCode, code, cubeArrayCode,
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

/-- The exact unconditioned atom field required by `prop_frame_measurable`. -/
theorem additive_framework_atom_bound {β : ℝ} (hβ : IsPisot β)
    {f : ℕ → ℤ} {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : ActivePrimeDivergence f) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass (companionMatrix (minpoly ℤ β))) /
      (J : ℝ) < 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ s w x e,
      (∑' ω, if ((additiveFramework hβ f C hC c hbound J hJ).scale Y).modelName θ s w
          (((additiveFramework hβ f C hC c hbound J hJ).scale Y).zStar s ω) = x ∧
        ((additiveFramework hβ f C hC c hbound J hJ).scale Y).eta s w
          (((additiveFramework hβ f C hC c hbound J hJ).scale Y).zStar s ω) = e
        then ((additiveFramework hβ f C hC c hbound J hJ).scale Y).p s ω else 0) ≤
      (∑' ω, if ((additiveFramework hβ f C hC c hbound J hJ).scale Y).eta s w
          (((additiveFramework hβ f C hC c hbound J hJ).scale Y).zStar s ω) = e
        then ((additiveFramework hβ f C hC c hbound J hJ).scale Y).p s ω else 0) *
          (2 : ℝ) ^ (-((additiveFramework hβ f C hC c hbound J hJ).scale Y).gain s w e) := by
  filter_upwards [eventually_active_reference_nat_atom (c := c) hβ hC hbound hdiv J hJ hgrid,
    eventually_active_model hc hbound hdiv] with Y hY hK θ s w
  have hZ : weightedPushforward (activeMassNat f C c hbound Y s)
      (fun ω => ((activeSourcesCode f C c Y).decode ω).2) =
      (activeReference f C c hbound Y).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact active_source_nat_model_marginal f C c hbound Y s (hK s)
  have hcap := LambertDigits.Examples.Poisson.Poisson.atom_bound_source_law (activeMassNat f C c hbound Y s)
    (active_mass_nat_has_sum f C c hbound Y s).summable
    (fun ω => ((activeSourcesCode f C c Y).decode ω).2) (activeReference f C c hbound Y).mass hZ
    (fun z => activeModelName hβ f C c J hJ Y θ s w ((activeFieldCode f C c Y).code z))
    (fun z => activeEtaNat f C hC c β Y s w ((activeFieldCode f C c Y).code z))
    (activeGainNat f C hC c Y s w) (by
      intro a e
      convert hY θ s w a e using 1 <;> congr <;> funext z <;> split_ifs <;> rfl)
  intro x e
  specialize hcap x e
  dsimp only [additiveFramework, additiveFrameworkScale, activeZStarNat, activeGainNat]
  dsimp only [activeGainNat] at hcap
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_active_reference_atom
#print axioms LambertDigits.Pisot.Transfer.additive_framework_atom_bound

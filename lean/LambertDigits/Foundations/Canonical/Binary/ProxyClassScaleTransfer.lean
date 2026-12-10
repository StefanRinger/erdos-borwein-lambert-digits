import LambertDigits.Foundations.Canonical.Binary.ProxyScaleTransfer
import LambertDigits.Foundations.Canonical.Binary.ProxyIntegratedCollision
import Mathlib.Data.Nat.Pairing

/-!
# Actual binary finite-class excess on one common scale set

This instantiates the finite-family transfer with the genuine source-pair
excess already controlled by the correlation import. All finite prime
cutoffs and valuation cutoffs share one logarithmically full scale set.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyClassScaleTransfer
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Collision FiniteEncoding ProxyScaleTransfer ProxyIntegratedCollision
  ProxyClassScales ProxyCollisionClosure ProxyPairDistance

def finiteClassExcessSum (sites S₀ : Finset ℕ) (k t : ℕ) (u : ℝ) : ℝ :=
  ∑ γ : FiniteValuationConfig sites S₀ k × Fin t,
    finiteClassExcess sites S₀ k t γ.1 γ.2 u

/-- The centre in the actual excess is exactly t times the squared natural
source-label density divided by two. -/
theorem finiteClassExcess_eq_proxy_density {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} {k t : ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p)
    (γ : FiniteProxyLabel d sites k t) (u : ℝ) :
    finiteClassExcess sites d.S₀ k t γ.1 γ.2 u =
      max 0 (classCollisionMean t (sourceClass sites d.S₀ k t γ.1 γ.2) u -
        (t : ℝ) * finiteProxyDensity d sites k t γ ^ 2 / 2) := by
  unfold finiteClassExcess collisionExcess collisionCenter
  rw [classDensity_eq_proxyDensity d hprime γ.1 γ.2]

theorem finiteClass_excess_scales (hImport : correlationImport)
    (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {sites S₀ : Finset ℕ} (k t : ℕ) (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
      Tendsto (dilationMean (finiteClassExcessSum sites S₀ k t))
        (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  exact finiteClass_dilation_scales
    (fun γ : FiniteValuationConfig sites S₀ k × Fin t =>
      finiteClassExcess sites S₀ k t γ.1 γ.2)
    (fun γ => finiteClassExcess_measurable sites S₀ k t γ.1 γ.2)
    (fun γ => finiteClassExcess_nonneg sites S₀ k t γ.1 γ.2)
    (fun γ _ _ hx => finiteClassExcess_integrable sites S₀ k t γ.1 γ.2 hx)
    (fun γ => finiteClass_integrated_excess hImport hModell hprime γ.1 γ.2)

set_option maxHeartbeats 800000 in
/-- One set works for every finite prime cutoff P and every finite valuation
cutoff k. It is selected for the countable paired family in a single use
of the existing common-scale theorem. -/
theorem common_primeCutoff_class_excess_scales (hImport : correlationImport)
    (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) (S₀ : Finset ℕ) (t : ℕ) :
    ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
      ∀ P k : ℕ, Tendsto (dilationMean (finiteClassExcessSum P.primesLE S₀ k t))
        (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  let A (R : ℕ) :=
    FiniteValuationConfig (Nat.unpair R).1.primesLE S₀ (Nat.unpair R).2 × Fin t
  letI : ∀ R, Fintype (A R) := fun R => inferInstance
  let G (R : ℕ) (γ : A R) : ℝ → ℝ :=
    finiteClassExcess (Nat.unpair R).1.primesLE S₀ (Nat.unpair R).2 t γ.1 γ.2
  have hm (R : ℕ) (γ : A R) : Measurable (G R γ) :=
    finiteClassExcess_measurable _ _ _ _ _ _
  have h0 (R : ℕ) (γ : A R) (u : ℝ) : 0 ≤ G R γ u :=
    finiteClassExcess_nonneg _ _ _ _ _ _ _
  have hi (R : ℕ) (γ : A R) (x y : ℝ) (hx : 1 ≤ x) :
      IntegrableOn (fun u => G R γ u / u) (Set.Icc x y) :=
    finiteClassExcess_integrable _ _ _ _ _ _ hx
  have hlim (R : ℕ) (γ : A R) : Tendsto (logarithmicMean (G R γ)) atTop (𝓝 0) :=
    finiteClass_integrated_excess hImport hModell
      (sites := (Nat.unpair R).1.primesLE) (S₀ := S₀)
      (k := (Nat.unpair R).2) (t := t)
      (fun _ hp => Nat.prime_of_mem_primesLE hp) γ.1 γ.2
  obtain ⟨𝒴, hY, hYlim⟩ := common_finiteClass_dilation_scales (A := A) G hm h0 hi hlim
  have hYlim' (R : ℕ) : Tendsto
      (dilationMean (finiteClassExcessSum (Nat.unpair R).1.primesLE S₀
        (Nat.unpair R).2 t)) (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
    exact hYlim R
  refine ⟨𝒴, hY, fun P k => ?_⟩
  simpa only [Nat.unpair_pair] using hYlim' (Nat.pair P k)

#print axioms finiteClassExcess_eq_proxy_density
#print axioms finiteClass_excess_scales
#print axioms common_primeCutoff_class_excess_scales

end LambertDigits.Binary.ProxyClassScaleTransfer

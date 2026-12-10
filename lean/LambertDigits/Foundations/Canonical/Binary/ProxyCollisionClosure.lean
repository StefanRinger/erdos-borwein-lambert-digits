import LambertDigits.Foundations.Canonical.Binary.ProxyClasses
import LambertDigits.Binary.PeriodicPairKernel
import LambertDigits.Foundations.Canonical.Binary.ProxyHighIntegrability

/-!
# The actual finite-class low-frequency limit

The retained valuation configuration and original source residue determine
one periodic source class. Its genuine divided collision sum has low
frequency limit `t * δ² / 2`; the imported high-frequency contribution is
kept explicitly, with its correct progression normalization `1/t`.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyCollisionClosure
open LambertDigits.Collision FiniteEncoding ProxyClasses ProxyFourier
  ProxyCollisionKernel ProxyHighFrequency PeriodicPairKernel

def classDensity (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) : ℝ :=
  LambertDigits.Arithmetic.Model.residueAverage (t * valuationPeriod sites k)
    (classIndicator sites S₀ k t x ξ)

def collisionCenter (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) : ℝ :=
  (t : ℝ) * classDensity sites S₀ k t x ξ ^ 2 / 2

theorem classDensity_eq_proxyDensity {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} {k t : ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites d.S₀ k) (ξ : Fin t) :
    classDensity sites d.S₀ k t x ξ = finiteProxyDensity d sites k t (x, ξ) :=
  classIndicator_mean d hprime x ξ

theorem collisionCenter_nonneg (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) :
    0 ≤ collisionCenter sites S₀ k t x ξ := by
  unfold collisionCenter
  positivity

theorem finiteClass_low_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
        (fun q => pairWeight tags (configurationUnit tags tags.bound x)
          (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
        (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤ ε := by
  letI : NeZero (valuationPeriod sites k) := ⟨(valuationPeriod_pos k hprime).ne'⟩
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [classKernel_model_uniform hModell tags hc hprime x ξ (ε / 2) hhalf,
    modelKernelSum_single_phase_uniform (classIndicator sites S₀ k t x ξ) ht
      (classIndicator_periodic sites S₀ k t x ξ)
      (classIndicator_boolean sites S₀ k t x ξ) ξ
      (classIndicator_sourcePhase sites S₀ k t x ξ) (ε / 2) hhalf]
    with X hactual hmodel
  intro u hu
  have h₁ := hactual u hu
  have h₂ : ‖modelKernelSum X u (Icc 1 (H X / t))
    (classPairWeight sites S₀ k t x ξ) -
    (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤ ε / 2 := by
    have hfun : (fun b n : ℕ => (classIndicator sites S₀ k t x ξ n : ℂ) *
        (classIndicator sites S₀ k t x ξ (n + t * b) : ℂ)) =
        classPairWeight sites S₀ k t x ξ := by
      funext b n
      rfl
    have hm := hmodel u hu
    rw [hfun] at hm
    simpa only [scaledCollisionCutoff, collisionCenter, classDensity,
      Complex.ofReal_div, Complex.ofReal_ofNat] using hm
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem finiteClass_full_error_le
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t)
    {X u ε : ℝ} (hL : 4 ≤ L₀ X)
    (hlow : ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
      (fun q => pairWeight tags (configurationUnit tags tags.bound x)
        (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
      (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤ ε) :
    ‖fullSum tags (configurationUnit tags tags.bound x)
      (configurationUnit tags tags.bound x) t ξ.val u (Icc 1 (H X / t))
      (fun q => t * q) - (collisionCenter sites S₀ k t x ξ : ℂ)‖ ≤
      ε + (1 / (t : ℝ)) *
        ‖highSum (fun θ => codeMarkTest tags (configurationUnit tags tags.bound x) (-θ))
          (codeMarkTest tags (configurationUnit tags tags.bound x))
          t ξ.val X u (Icc 1 (H X / t)) (fun q => t * q)‖ := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  rw [fullSum_eq_low_add_high tags _ _ t ht ξ.val hL]
  calc
    _ ≤ ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
          (fun q => pairWeight tags (configurationUnit tags tags.bound x)
            (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
          (collisionCenter sites S₀ k t x ξ : ℂ)‖ +
        ‖(1 / (t : ℂ)) * highSum
          (fun θ => codeMarkTest tags (configurationUnit tags tags.bound x) (-θ))
          (codeMarkTest tags (configurationUnit tags tags.bound x))
          t ξ.val X u (Icc 1 (H X / t)) (fun q => t * q)‖ := by
      simpa only [add_sub_right_comm] using
        norm_add_le
          (kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
            (fun q => pairWeight tags (configurationUnit tags tags.bound x)
              (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
            (collisionCenter sites S₀ k t x ξ : ℂ)) _
    _ ≤ _ := by
      simp only [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      exact add_le_add hlow le_rfl

#print axioms finiteClass_low_uniform
#print axioms finiteClass_full_error_le

end LambertDigits.Binary.ProxyCollisionClosure

/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeExtension
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelations

/-! # The short prime prescription in both half-density prefix laws

Only the interval (0,X] is used in this file. Every shifted argument is at
most 2X eventually, so the exact local extension preserves the whole sum.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: prop:half-import (Proposition E.16(i)), the exact rounded shift radius is eventually smaller than X. -/
theorem halfShiftRadius_eventually_le_self :
    ∀ᶠ X : ℝ in atTop, halfShiftRadius X ≤ X := by
  filter_upwards [halfShiftRadius_eventually_le,
    halfLambdaPower_le_sqrt 3 (by norm_num),
    tendsto_lam.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℝ)]
      with X hR hpower hlam hX
  have hp : (lam X) ^ (3 : ℕ) ≤ Real.sqrt X := by
    simpa only [Real.rpow_ofNat] using hpower
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hpoly : 3 * (lam X) ^ (2 : ℕ) ≤ (lam X) ^ (3 : ℕ) := by
    nlinarith [mul_nonneg (sq_nonneg (lam X)) (sub_nonneg.mpr hlam)]
  exact hR.trans (hpoly.trans (hp.trans hsqrt))

/-- Paper: prop:half-import (Proposition E.16(ii)), the actual prefix at X only needs the prime prescription through 2X. -/
theorem halfExponentialPrefixCorrelation :
    ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
        c₁ * Real.sqrt (lam X) ≤ halfMismatch P₀ A X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            (ℓ : ℝ)/X * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) := by
  obtain ⟨C,hC,hcorr⟩ := halfExponentialCorrelation
  refine ⟨C,hC,?_⟩
  intro c₁ hc₁
  obtain ⟨a,ha,hcorr⟩ := hcorr c₁ hc₁
  refine ⟨a,ha,?_⟩
  intro A hA B hB
  obtain ⟨Xp,hXp,hp⟩ := hcorr A hA B hB
  obtain ⟨Xr,hr⟩ := eventually_atTop.mp
    (as_eventually_exp_sqrt_lam_le_sqrt 1 a (by norm_num))
  refine ⟨max Xp (max Xr 1),hXp.trans (le_max_left _ _),?_⟩
  intro X hXX P₀ hM hDelta g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ ℓ
    hℓ hℓR hneq hh₁ hh₂
  have hXpX := (le_max_left _ _).trans hXX
  have hXrX := (le_max_left _ _).trans ((le_max_right _ _).trans hXX)
  have hX : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXX)
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hR : Real.exp (a * Real.sqrt (lam X)) ≤ X := by
    have hh := hr X hXrX
    change 1 * Real.exp (a * Real.sqrt (lam X)) ≤ Real.sqrt X at hh
    have hh' : Real.exp (a * Real.sqrt (lam X)) ≤ Real.sqrt X := by
      simpa only [one_mul] using hh
    exact hh'.trans hsqrt
  apply prefixBound_of_primeExtension hg₁ (by linarith) (by positivity)
    hprime h₁ h₂ r ℓ (hh₁.trans hR)
  intro f hf hfprime
  exact (hp X hXpX P₀ hM hDelta f g₂ θ hf hg₂ hfprime haway
    r h₁ h₂ ℓ hℓ hℓR hneq hh₁ hh₂ X hsqrt le_rfl).1

/-- Paper: prop:half-import (Proposition E.16(i)), the uniform little-o prefix law with only primes through 2X, preserving independent fixed mismatch and prescription cutoffs. -/
theorem halfPolynomialPrefixCorrelation :
    ∃ C_AS : ℝ, 0 < C_AS ∧ ∃ error : ℝ → ℝ,
      Tendsto (fun X => (lam X) ^ (2 : ℕ) * error X) atTop (𝓝 0) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ A' : ℝ, 1 ≤ A' → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1/2) B →
        C_AS * Real.log (lam X) ≤ halfMismatch P₀ A' X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ), h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ halfShiftRadius X → |(h₂ : ℝ)| ≤ halfShiftRadius X →
            ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r 1 0 ⌊X⌋₊‖ / X ≤ error X := by
  obtain ⟨C,hC,error,herror,hcorr⟩ := halfPolynomialCorrelation
  have he : Tendsto (fun X => (lam X) ^ (2 : ℕ) * |error X|) atTop (𝓝 0) := by
    have hh := herror.abs
    simpa only [abs_mul, abs_pow, sq_abs, abs_zero] using hh
  refine ⟨C,hC,(fun X => |error X|),he,?_⟩
  intro A hA A' hA' B hB
  obtain ⟨Xp,hXp,hp⟩ := hcorr A hA A' hA' B hB
  obtain ⟨Xr,hr⟩ := eventually_atTop.mp halfShiftRadius_eventually_le_self
  refine ⟨max Xp (max Xr 1),hXp.trans (le_max_left _ _),?_⟩
  intro X hXX P₀ hM hDelta g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ hneq hh₁ hh₂
  have hXpX := (le_max_left _ _).trans hXX
  have hXrX := (le_max_left _ _).trans ((le_max_right _ _).trans hXX)
  have hX : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXX)
  have hsqrt : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX)
  have hbound := prefixBound_of_primeExtension (g₂ := g₂) hg₁ (by linarith : 0 ≤ X)
    (abs_nonneg (error X)) hprime h₁ h₂ r 1 (hh₁.trans (hr X hXrX))
  have hf : ∀ f : ℕ → ℂ, PositiveBoundedMultiplicative f →
      PartialPrimeValues P₀ A X f θ →
      ((1 : ℕ) : ℝ)/X * ‖progressionCorrelationSum f g₂ h₁ h₂ r 1 0 ⌊X⌋₊‖ ≤ |error X| := by
    intro f hfm hfp
    have hh := (hp X hXpX P₀ hM hDelta f g₂ θ hfm hg₂ hfp haway
      r h₁ h₂ hneq hh₁ hh₂ X hsqrt le_rfl).1
    have hh' := hh.trans (le_abs_self (error X))
    simpa only [Nat.cast_one, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh'
  have hh := hbound hf
  simpa only [Nat.cast_one, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh

#print axioms halfShiftRadius_eventually_le_self
#print axioms halfExponentialPrefixCorrelation
#print axioms halfPolynomialPrefixCorrelation
end LambertDigits.Correlation.Construction

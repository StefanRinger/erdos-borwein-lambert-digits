/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeExtension
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Main
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PrimeBlockInput

/-! # The short prime prescription in the partially active AS prefix theorem

The existing local extension preserves every positive argument used by the
prefix at X, including arbitrary higher prime powers. The original absolute
constant is retained; only the scale threshold is enlarged.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: thm:AS (Theorem E.1), the prefix at X only needs the prime
prescription through 2X. One absolute C precedes every density κ; a depends
only on κ, and the threshold depends only on A, κ and the Mertens bound B. -/
theorem theoremASPartialPrefixUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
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
  obtain ⟨C,hC,hcorr⟩ := theoremASPartialUniform primeBlockInput
  refine ⟨C,hC,?_⟩
  intro κ hκ hκone hhalf
  obtain ⟨a,ha,hcorr⟩ := hcorr κ hκ hκone hhalf
  refine ⟨a,ha,?_⟩
  intro A hA B hB
  obtain ⟨Xp,hXp,hp⟩ := hcorr A hA B hB
  obtain ⟨Xr,hr⟩ := eventually_atTop.mp
    (as_eventually_exp_sqrt_lam_le_sqrt 1 a (by norm_num))
  refine ⟨max Xp (max Xr 1),hXp.trans (le_max_left _ _),?_⟩
  intro X hXX P₀ hM g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ ℓ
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
  exact (hp X hXpX P₀ hM f g₂ θ hf hg₂ hfprime haway
    r h₁ h₂ ℓ hℓ hℓR hneq hh₁ hh₂ X hsqrt le_rfl).1

/-- Paper: thm:AS (Theorem E.1), the stated polynomial modulus range is
eventually contained in the original exponential modulus range. -/
theorem eventually_polynomialModulus_le_exponential {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, lam X ^ (25 : ℕ) ≤ Real.exp (a * Real.sqrt (lam X)) := by
  have hlim : Tendsto
      (fun X => lam X ^ (25 : ℕ) * Real.exp (-a * Real.sqrt (lam X)))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 50 a ha).comp
      as_tendsto_sqrt_lam
    apply ht.congr'
    filter_upwards [as_tendsto_lam.eventually_ge_atTop 0] with X hX
    simp only [Function.comp_apply, Real.rpow_ofNat]
    change 0 ≤ lam X at hX
    change Real.sqrt (lam X) ^ (50 : ℕ) * Real.exp (-a * Real.sqrt (lam X)) =
      lam X ^ (25 : ℕ) * Real.exp (-a * Real.sqrt (lam X))
    rw [show Real.sqrt (lam X) ^ (50 : ℕ) = lam X ^ (25 : ℕ) by
      calc
        Real.sqrt (lam X) ^ (50 : ℕ) =
            (Real.sqrt (lam X) ^ (2 : ℕ)) ^ (25 : ℕ) := by rw [← pow_mul]
        _ = lam X ^ (25 : ℕ) := by rw [Real.sq_sqrt hX]]
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with X hX
  rw [neg_mul, Real.exp_neg] at hX
  have h := (mul_inv_lt_iff₀ (Real.exp_pos (a * Real.sqrt (lam X)))).mp hX
  simpa only [one_mul] using h.le

/-- Paper: thm:AS (Theorem E.1), the literal polynomial modulus corollary
for the 2X-prime-prescription prefix, with the original absolute C and a(κ). -/
theorem theoremASPartialPrefixPolynomialUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PrefixPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ lam X ^ (25 : ℕ) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            (ℓ : ℝ)/X * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤
              C * Real.exp (-(a * Real.sqrt (lam X))) := by
  obtain ⟨C, hC, hcorr⟩ := theoremASPartialPrefixUniform
  refine ⟨C, hC, ?_⟩
  intro κ hκ hκone hhalf
  obtain ⟨a, ha, hcorr⟩ := hcorr κ hκ hκone hhalf
  refine ⟨a, ha, ?_⟩
  intro A hA B hB
  obtain ⟨Xp, hXp, hp⟩ := hcorr A hA B hB
  obtain ⟨Xm, hm⟩ := eventually_atTop.mp (eventually_polynomialModulus_le_exponential ha)
  refine ⟨max Xp Xm, hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hM g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ ℓ
    hℓ hℓR hneq hh₁ hh₂
  exact hp X ((le_max_left _ _).trans hXX) P₀ hM g₁ g₂ θ hg₁ hg₂ hprime
    haway r h₁ h₂ ℓ hℓ (hℓR.trans (hm X ((le_max_right _ _).trans hXX)))
    hneq hh₁ hh₂

/-- Paper: thm:AS (Theorem E.1), the literal polynomial modulus corollary
for both original intervals at every inner scale, with the original absolute C. -/
theorem theoremASPartialPolynomialUniform :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → κ ≠ (1/2 : ℝ) →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ κ B →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1/2 : ℝ) * lam X ^ (-(1/4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ lam X ^ (25 : ℕ) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              (ℓ : ℝ)/u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) ∧
              (ℓ : ℝ)/u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2*u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) := by
  obtain ⟨C, hC, hcorr⟩ := theoremASPartialUniform primeBlockInput
  refine ⟨C, hC, ?_⟩
  intro κ hκ hκone hhalf
  obtain ⟨a, ha, hcorr⟩ := hcorr κ hκ hκone hhalf
  refine ⟨a, ha, ?_⟩
  intro A hA B hB
  obtain ⟨Xp, hXp, hp⟩ := hcorr A hA B hB
  obtain ⟨Xm, hm⟩ := eventually_atTop.mp (eventually_polynomialModulus_le_exponential ha)
  refine ⟨max Xp Xm, hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hM g₁ g₂ θ hg₁ hg₂ hprime haway r h₁ h₂ ℓ
    hℓ hℓR hneq hh₁ hh₂ u hu hux
  exact hp X ((le_max_left _ _).trans hXX) P₀ hM g₁ g₂ θ hg₁ hg₂ hprime
    haway r h₁ h₂ ℓ hℓ (hℓR.trans (hm X ((le_max_right _ _).trans hXX)))
    hneq hh₁ hh₂ u hu hux

#check @theoremASPartialPrefixUniform
#print axioms theoremASPartialPrefixUniform
#check @eventually_polynomialModulus_le_exponential
#print axioms eventually_polynomialModulus_le_exponential
#check @theoremASPartialPrefixPolynomialUniform
#print axioms theoremASPartialPrefixPolynomialUniform
#check @theoremASPartialPolynomialUniform
#print axioms theoremASPartialPolynomialUniform
end LambertDigits.Correlation.Construction
